#!/usr/bin/env python3
"""Build or check an author's working copy from authoring/MANIFEST.tsv.

    python3 scripts/author_copy.py build  DEST --brief BRIEF.md --record RECORD [--sources DIR]
    python3 scripts/author_copy.py verify DEST --record RECORD

`build` makes DEST, which must not exist or must be empty, with exactly the files
the manifest lists, the brief as BRIEF.md, and an empty Draft folder. It writes
RECORD: one line for each file in the copy, its SHA-256 and its path. RECORD and
the brief must lie outside DEST, DEST must not lie inside the path of RECORD, and
RECORD must not exist yet, so that `build` overwrites nothing.

`verify` compares DEST with RECORD after the author has worked. A file the author
was given must be unchanged. Anything new must be Draft.lean, under Draft/, the
author's notes file NOTES.md, under .lake/ (Lean's build folder) or
lake-manifest.json. It prints every difference and exits 1 if there is one.

RECORD says what the copy held when it was built. It does not say where a file
came from, and neither `build` nor `verify` shows that afterwards: to know that a
file of the copy is the one the manifest names, compare it with that source.

A line of the manifest has two or three fields, separated by tabs: where the file
comes from, its place in the copy, and a SHA-256. `build` checks every line
before it writes anything, and refuses the whole manifest if one line is wrong.

Where a file comes from:

- a path in the working tree of this repository;
- a path under sources/, for a source document. These are not kept in the
  repository: `build` takes them from the folder given with --sources. Such a
  line must give the SHA-256, as SOURCES.md has it;
- COMMIT:PATH, for the file PATH as it was at a commit of this repository, and
  not as it is in the working tree. COMMIT is the full identifier of the commit,
  40 hexadecimal digits in lower case. `build` asks git, and refuses unless
  COMMIT is a commit and PATH is an ordinary file in it. It asks git not to use
  replacement objects. No other use of a colon is allowed, so a shortened
  identifier is refused and is not taken for a path.

The manifest is UTF-8 with a line feed at the end of each line. Every path is
relative, with `/` between its parts, and has no part that is empty, `.` or
`..`, and no control, format or line-separating character of Unicode. A path in
the working tree or
under sources/ must lead to an ordinary file without passing through a symbolic
link. A place in the copy may not be, or lie under, BRIEF.md, Draft, Draft.lean,
NOTES.md, .lake or lake-manifest.json, and no two lines may give the same place,
or one a folder that holds another. Where a line gives a SHA-256, the file must
have it. A line that is not empty and does not begin with `#` is a line of the
manifest, and must have its fields.

`build` reads the file of each line once, while it checks the manifest, and
writes what it read: the SHA-256 it checked is that of the bytes it writes.
"""
import argparse
import hashlib
import pathlib
import re
import subprocess
import sys
import unicodedata

ROOT = pathlib.Path(__file__).resolve().parent.parent
MANIFEST = ROOT / "authoring" / "MANIFEST.tsv"
MAY_ADD = ("Draft.lean", "Draft/", ".lake/", "lake-manifest.json", "NOTES.md")
# What a given file's place may not be or lie under: the brief, and what MAY_ADD names.
KEPT_FREE = ("BRIEF.md",) + tuple(name.rstrip("/") for name in MAY_ADD)
HEX64 = re.compile(r"^[0-9a-f]{64}$")
AT_COMMIT = re.compile(r"^([0-9a-f]{40}):([^:]+)$")
FILE_MODES = ("100644", "100755")


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for block in iter(lambda: f.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()


def manifest():
    """The lines of the manifest, as (from, to, sha256), and the lines that are malformed."""
    rows, problems = [], []
    try:
        text = MANIFEST.read_bytes().decode("utf-8")
    except UnicodeDecodeError:
        return [], ["the manifest is not UTF-8"]
    if text and not text.endswith("\n"):
        problems.append("the last line of the manifest does not end with a line feed")
    for line in text.split("\n"):
        if line == "" or line.startswith("#"):
            continue
        parts = line.split("\t")
        if len(parts) not in (2, 3):
            problems.append(f"not two or three fields: {line}")
            continue
        rows.append((parts[0], parts[1], parts[2] if len(parts) == 3 else ""))
    return rows, problems


def listing(dest):
    out = {}
    for p in sorted(dest.rglob("*")):
        if p.is_file() and not p.is_symlink():
            out[p.relative_to(dest).as_posix()] = sha256(p)
        elif p.is_symlink():
            out[p.relative_to(dest).as_posix()] = "SYMLINK"
    return out


def plain(path):
    """A relative path with `/` between its parts, no part empty, `.` or `..`, and no
    character of a Unicode category that begins with C (control, format and the like) or
    that separates lines or paragraphs (Zl, Zp)."""
    return (path != "" and "\\" not in path and ":" not in path
            and all(unicodedata.category(ch)[0] != "C" and unicodedata.category(ch) not in ("Zl", "Zp")
                    for ch in path)
            and all(part not in ("", ".", "..") for part in path.split("/")))


def may_add(path):
    """A place where the author or Lean may add a file."""
    return path in MAY_ADD or any(path.startswith(p) for p in MAY_ADD if p.endswith("/"))


def inside(path, folder):
    """`path` is `folder` or lies within it. Both are resolved."""
    return path == folder or folder in path.parents


def from_tree(src, sources):
    """The bytes of a manifest entry that is a path in the working tree or under sources/,
    and None; or None and why it is not an ordinary file reached without a symbolic link."""
    if src.startswith("sources/"):
        root, rest = sources, src[len("sources/"):]
    else:
        root, rest = ROOT, src
    path = root / rest
    if path.resolve() != root.resolve() / rest:
        return None, "the path passes through a symbolic link, or is one"
    if not path.is_file():
        return None, "there is no ordinary file there"
    return path.read_bytes(), None


def git(*args):
    return subprocess.run(["git", "--no-replace-objects", "-C", str(ROOT), *args],
                          capture_output=True)


def at_commit(commit, path):
    """The bytes of the file `path` at `commit`, and None; or None and why git has no
    ordinary file there."""
    kind = git("cat-file", "-t", commit)
    if kind.returncode != 0:
        return None, "git has no such object"
    if kind.stdout.decode().strip() != "commit":
        return None, "it names a " + kind.stdout.decode().strip() + ", not a commit"
    tree = git("ls-tree", "-z", commit, "--", path)
    if tree.returncode != 0:
        return None, "git could not list it"
    entries = [e for e in tree.stdout.decode(errors="replace").split("\0") if e]
    if len(entries) != 1:
        return None, "the commit has no such path"
    meta, _, name = entries[0].partition("\t")
    fields = meta.split(" ")
    if name != path or len(fields) != 3:
        return None, "the commit has no such path"
    mode, what, blob = fields
    if what != "blob" or mode not in FILE_MODES:
        return None, f"it is not an ordinary file there ({mode} {what})"
    data = git("cat-file", "blob", blob)
    if data.returncode != 0:
        return None, "git could not read it"
    return data.stdout, None


def check_manifest(sources):
    """The lines of the manifest, the bytes read for each place in the copy, and every
    problem found. Nothing is written."""
    rows, problems = manifest()
    places = [dst for _, dst, _ in rows]
    for dst in sorted(set(places)):
        if places.count(dst) > 1:
            problems.append(f"named twice as a place in the copy: {dst}")
        if not plain(dst):
            problems.append(f"not a plain relative path: {dst!r}")
        elif dst.split("/")[0] in KEPT_FREE:
            problems.append(f"not a place a given file may have: {dst}")
        elif any(other.startswith(dst + "/") for other in places):
            problems.append(f"a place that is also a folder of another: {dst}")
    content = {}
    for src, dst, digest in rows:
        if digest and not HEX64.match(digest):
            problems.append(f"not a SHA-256: {src}: {digest}")
            continue
        if ":" in src:
            m = AT_COMMIT.match(src)
            if not m or not plain(m.group(2)):
                problems.append(f"not COMMIT:PATH with a full commit identifier: {src}")
                continue
            data, why = at_commit(m.group(1), m.group(2))
        elif not plain(src):
            problems.append(f"not a plain relative path: {src!r}")
            continue
        elif src.startswith("sources/") and not digest:
            problems.append(f"a source document without its SHA-256: {src}")
            continue
        else:
            data, why = from_tree(src, sources)
        if data is None:
            problems.append(f"missing: {src} ({why})")
        elif digest and hashlib.sha256(data).hexdigest() != digest:
            problems.append(f"wrong SHA-256: {src}")
        else:
            content[dst] = data
    return rows, content, problems


def build(dest, brief, record, sources):
    if dest.exists() and any(dest.iterdir()):
        sys.exit(f"refusing: {dest} exists and is not empty")
    rows, content, problems = check_manifest(sources)
    brief_text = None
    if inside(brief, dest):
        problems.append(f"the brief lies inside the copy: {brief}")
    elif not brief.is_file():
        problems.append(f"missing brief: {brief}")
    else:
        brief_text = brief.read_bytes()
    if inside(record, dest):
        problems.append(f"the record lies inside the copy: {record}")
    if inside(dest, record):
        problems.append(f"the copy lies inside the record's path: {record}")
    if record.exists() or record.is_symlink():
        problems.append(f"the record exists already: {record}")
    if problems:
        sys.exit("refusing:\n  " + "\n  ".join(problems))
    dest.mkdir(parents=True, exist_ok=True)
    for _, dst, _ in rows:
        target = dest / dst
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(content[dst])
    (dest / "BRIEF.md").write_bytes(brief_text)
    (dest / "Draft").mkdir()
    expected = {dst for _, dst, _ in rows} | {"BRIEF.md"}
    found = listing(dest)
    if set(found) != expected:
        sys.exit(f"the copy does not hold exactly the listed files: {sorted(set(found) ^ expected)}")
    if any((dest / "Draft").iterdir()):
        sys.exit("the Draft folder is not empty")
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
        if not may_add(path):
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
