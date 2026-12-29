# The documentation site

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

Open `_site/index.html` to read the result. `--base-url URL` adds the tags for link previews,
which need the site's own address; every other link is the same with or without it. The output
folder must be missing, empty or an earlier output of the builder.

## What it reads

The project's data on the pages comes from `docs/generated/codicil.json` and from nothing
else. The builder also reads the brand files that it copies, with `assets/MANIFEST.tsv`; the
stylesheet; and `NOTICE.md`, which it renders whole, because the pages quote ECMA-335 and the
augments document.

The pages link to the documents written by hand, such as `CHARTER.md` and `docs/process.md`,
at the commit given. The builder does not render or open them, so it cannot tell whether they
exist.

## What it checks

A build that fails a check says which on a line beginning `FAIL`. It checks that:

- the data has the fields that the builder knows, and no others;
- every reference resolves, except to a section or a declaration that the data does not record;
- every link within the site leads to a page and a place that exist;
- no two records have the same address;
- the strings of the data hold only the markup that the builder supports;
- each brand file matches the manifest, and every copied file is exact;
- the stylesheet's colours are on the brand's palette;
- every block quote of `NOTICE.md` is on the notice page word for word;
- the pages hold no script and no path of the machine that built them, and load nothing from
  another site;
- two renderings of the same data are the same.

These checks are about the site. They say nothing about whether a rule reads the standard
correctly.
