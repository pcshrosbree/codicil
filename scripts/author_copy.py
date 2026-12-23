#!/usr/bin/env python3
"""Build or check an author's working copy from authoring/MANIFEST.tsv.

    python3 scripts/author_copy.py build  DEST --brief BRIEF.md --record RECORD [--sources DIR]
    python3 scripts/author_copy.py verify DEST --record RECORD

`build` makes DEST, which must not exist or must be empty, with exactly the files
the manifest lists, the brief as BRIEF.md, and an empty Draft folder. It writes
RECORD: one line for each file in the copy, its SHA-256 and its path.

`verify` compares DEST with RECORD after the author has worked. A file the author
was given must be unchanged. Anything new must be Draft.lean, under Draft/, the
author's notes file NOTES.md, under .lake/ (Lean's build folder) or
lake-manifest.json. It prints every difference and exits 1 if there is one.

The source documents are not kept in the repository. `build` takes them from
sources/ and refuses unless each has the SHA-256 the manifest gives.

A manifest entry of the form COMMIT:PATH, where COMMIT is the full identifier of
a commit of this repository (40 hexadecimal digits, in lower case), is the file
PATH as it was at that commit, and not as it is in the working tree. `build`
reads it from git, and refuses if git does not have a file there. No file of the
working tree can be named in that form.

`build` also refuses a manifest that names one place in the copy twice, or that
names BRIEF.md or the Draft folder as a place.

`verify` compares the copy with the record that `build` wrote. It does not show
that `build` took the files the manifest names: the record is the evidence of
that, and it is to be read when the copy is made.
"""
import argparse
import hashlib
import pathlib
import re
import shutil
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
MANIFEST = ROOT / "authoring" / "MANIFEST.tsv"
MAY_ADD = ("Draft.lean", "Draft/", ".lake/", "lake-manifest.json", "NOTES.md")


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def manifest():
    rows = []
    for line in MANIFEST.read_text().splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        parts = line.split("\t")
        src, dst = parts[0], parts[1]
        digest = parts[2].strip() if len(parts) > 2 else ""
        rows.append((src, dst, digest))
    return rows


def listing(dest):
    out = {}
    for p in sorted(dest.rglob("*")):
        if p.is_file() and not p.is_symlink():
            out[p.relative_to(dest).as_posix()] = sha256(p)
        elif p.is_symlink():
            out[p.relative_to(dest).as_posix()] = "SYMLINK"
    return out


AT_COMMIT = re.compile(r"^([0-9a-f]{40}):(.+)$")
RESERVED = ("BRIEF.md", "Draft", "Draft.lean", "NOTES.md")


def origin(src, sources):
    """Where a manifest entry is read from: source documents come from `sources`."""
    if src.startswith("sources/"):
        return sources / src[len("sources/"):]
    return ROOT / src


def at_commit(src):
    """The bytes of a manifest entry COMMIT:PATH, and None for a problem; or None and what
    git said, if git does not have a file there."""
    kind = subprocess.run(["git", "-C", str(ROOT), "cat-file", "-t", src],
                          capture_output=True, text=True)
    if kind.returncode != 0:
        return None, kind.stderr.strip() or "git does not have it"
    if kind.stdout.strip() != "blob":
        return None, "it is a " + kind.stdout.strip() + ", not a file"
    blob = subprocess.run(["git", "-C", str(ROOT), "cat-file", "blob", src], capture_output=True)
    if blob.returncode != 0:
        return None, blob.stderr.decode(errors="replace").strip() or "git could not read it"
    return blob.stdout, None


def build(dest, brief, record, sources):
    if dest.exists() and any(dest.iterdir()):
        sys.exit(f"refusing: {dest} exists and is not empty")
    problems = []
    rows = manifest()
    places = [dst for _, dst, _ in rows]
    for dst in sorted(set(places)):
        if places.count(dst) > 1:
            problems.append(f"named twice as a place in the copy: {dst}")
        if dst in RESERVED or dst.startswith("Draft/"):
            problems.append(f"not a place a given file may have: {dst}")
    old = {}
    for src, _, digest in rows:
        if AT_COMMIT.match(src):
            data, why = at_commit(src)
            if data is None:
                problems.append(f"missing: {src} ({why})")
            elif digest and hashlib.sha256(data).hexdigest() != digest:
                problems.append(f"wrong SHA-256: {src}")
            else:
                old[src] = data
            continue
        path = origin(src, sources)
        if not path.is_file():
            problems.append(f"missing: {src}")
        elif digest and sha256(path) != digest:
            problems.append(f"wrong SHA-256: {src}")
    if not brief.is_file():
        problems.append(f"missing brief: {brief}")
    if problems:
        sys.exit("refusing:\n  " + "\n  ".join(problems))
    dest.mkdir(parents=True, exist_ok=True)
    for src, dst, _ in rows:
        target = dest / dst
        target.parent.mkdir(parents=True, exist_ok=True)
        if src in old:
            target.write_bytes(old[src])
        else:
            shutil.copyfile(origin(src, sources), target)
    shutil.copyfile(brief, dest / "BRIEF.md")
    (dest / "Draft").mkdir()
    expected = {dst for _, dst, _ in rows} | {"BRIEF.md"}
    found = listing(dest)
    if set(found) != expected:
        sys.exit(f"the copy does not hold exactly the listed files: {sorted(set(found) ^ expected)}")
    lines = [f"{digest}  {path}" for path, digest in sorted(found.items())]
    record.parent.mkdir(parents=True, exist_ok=True)
    record.write_text("\n".join(lines) + "\n")
    print(f"built {dest}: {len(found)} files; record {record}")
    return 0


def verify(dest, record):
    given = {}
    for line in record.read_text().splitlines():
        digest, path = line.split("  ", 1)
        given[path] = digest
    found = listing(dest)
    problems = []
    for path, digest in given.items():
        if path not in found:
            problems.append(f"removed: {path}")
        elif found[path] != digest:
            problems.append(f"changed: {path}")
    added = sorted(set(found) - set(given))
    for path in added:
        if not (path in MAY_ADD or any(path.startswith(p) for p in MAY_ADD if p.endswith("/"))):
            problems.append(f"added outside Draft: {path}")
        if found[path] == "SYMLINK" and not path.startswith(".lake/"):
            problems.append(f"symbolic link: {path}")
    drafts = [p for p in added if not p.startswith(".lake/")]
    print(f"{len(given)} files given; {len(drafts)} added by the author: {drafts}")
    for p in problems:
        print("PROBLEM: " + p)
    print("RESULT: " + ("FAIL" if problems else "PASS"))
    return 1 if problems else 0


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["build", "verify"])
    ap.add_argument("dest", type=pathlib.Path)
    ap.add_argument("--brief", type=pathlib.Path)
    ap.add_argument("--record", type=pathlib.Path, required=True)
    ap.add_argument("--sources", type=pathlib.Path, default=ROOT / "sources",
                    help="the folder holding the source documents (default: sources/)")
    a = ap.parse_args()
    if a.mode == "build":
        if a.brief is None:
            sys.exit("build needs --brief")
        return build(a.dest.resolve(), a.brief.resolve(), a.record.resolve(), a.sources.resolve())
    return verify(a.dest.resolve(), a.record.resolve())


if __name__ == "__main__":
    sys.exit(main())
