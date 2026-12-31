# The documentation site

> *The program in this folder renders the documentation site from the project's data file and
> checks what it renders. Below are the command, what it reads, and what it checks.*

This folder holds the program that builds the project's documentation site as static HTML.
Nothing in it is part of the specification library or of its proofs.

- `build.py`: the builder. It needs Python 3.10 or later and nothing else.
- `site.css`: the one stylesheet, written by hand.
- `test_build.py`: the builder's tests.

## Build and test

From the root of the repository, with the full hash of the commit in place of `SHA`:

```
python3 site/build.py --data docs/generated/codicil.json --assets assets --notice NOTICE.md --out _site --commit SHA
python3 -m unittest discover -s site
```

Open `_site/index.html` to read the result. `--base-url URL` adds the tags that need the
site's own address, and the preview image that one of them names; the rest of a page is the
same with or without it.

The output folder must be missing or empty. To build again, remove it first: the builder deletes
nothing and replaces nothing. It refuses any other folder and leaves it as it is. The folder may
not itself be a link, and its path may not contain `..`. If writing fails part-way, the builder
says that the folder is incomplete, and it must be removed before the next build.

## What it reads

The project's data on the pages comes from `docs/generated/codicil.json` and from nothing
else. The builder also reads the brand files that it copies, with `assets/MANIFEST.tsv`; the
stylesheet; and `NOTICE.md`, which it renders whole, because the pages quote ECMA-335 and the
augments document.

The pages link to the documents written by hand, such as `CHARTER.md` and `docs/process.md`,
at the commit given. The builder does not render or open them, so it cannot tell whether they
exist.

## What it checks

A build that fails a check names it on a line beginning `FAIL`, and writes nothing, unless the
failure is in the last check below, which reads what was written. It checks, among other
things, that:

- the data has exactly the fields that the builder knows;
- every reference in the data resolves, but for a section or a declaration that the data does
  not record, in the four fields that `OUTSIDE` in `build.py` lists;
- every link within the site leads to a file of the output, and to an anchor in it where it
  names one; no link is empty or stands inside another;
- the tags of each page close in order;
- no two records have the same address, with one exception: a definition and a declaration of
  the same name in the same file share an entry;
- in each string of the data (except the Lean text and the text of the notice) there is no
  line break, the backticks pair up, and every link is a link to a rule;
- every family of instructions appears in exactly one subject, and only once in it (the index
  of the rules is made from the subjects);
- the notice that the data file carries is the file `NOTICE.md`, character for character;
- each brand file that is copied has the size and the SHA-256 that the manifest gives;
- each colour in the stylesheet is one of the site's five permitted brand colours, or one of
  them at an opacity, or a `color-mix()` of two of them;
- the stylesheet holds only rules, and `@media` blocks of rules, and its values use only the
  functions and the plain words that `build.py` lists, none of which loads a file or names a
  colour;
- the block quotes of the notice page are those of `NOTICE.md`, word for word and in order;
- no page or copied file has a script element, and no page has a stylesheet, icon or image from
  another site;
- no page or copied file holds `data`, `home` or `tmp` between two slashes, the start of a path
  on the building machine; no other form of path is looked for;
- two renderings of the same data are the same;
- each copied file, read back from the output folder, is the same as its original.

The brand's SVG files are copied as they are. The builder does not look in them for references
to other files. `scripts/check_assets.py` does that when someone runs it; the CI workflow
checks the brand files against their manifest only. It also runs this folder's tests and
builds the site.

These checks are about the site. They say nothing about whether a rule reads the standard
correctly.
