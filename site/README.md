# The documentation site

> *The program in this folder renders the documentation site from the project's data file and
> checks what it renders. Below are the command, what it reads, and what it checks.*

This folder holds the program that builds the project's documentation site as static HTML.
Nothing in it is part of the specification library or of its proofs.

- `build.py`: the builder. It needs Python 3.10 or later and nothing else.
- `site.css`: the one stylesheet, written by hand.
- `site.js`: the one script, written by hand. You can read every page and follow its links
  without it.
- `text.json`: the full sentences on the pages that do not come from the data, but for one
  that the builder holds. See "The text of the pages".
- `fonts/`: the four font files of Newsreader that the stylesheet names, their licence
  (`OFL.txt`) and `MANIFEST.tsv`. The font files and the licence are the publisher's own,
  unchanged. `OFL.txt` is the SIL Open Font License 1.1. The manifest gives the size, the
  SHA-256 and the source of each font file and of the licence.
- `test_build.py`: the builder's tests.
- `fixed-pages.txt`: the addresses of pages that do not correspond to records, such as the
  indexes. A test compares this list with the built site, so that a change to the builder
  cannot drop one of these pages unnoticed.

## Build and test

From the root of the repository, with the full hash of the commit in place of `SHA`:

```
python3 site/build.py --data docs/generated/codicil.json --assets assets --notice NOTICE.md --out _site --commit SHA
python3 -m unittest discover -s site
```

Open `_site/index.html` to read the result. With `--base-url URL`, the builder adds the tags
that give each page's address, and the preview image that one of them names. It also writes
`404.html`, which the host shows at an address the site does not have, and `sitemap.xml`, which
lists the address of every other page. The rest of each page is the same with or without the
option.

`404.html` is served at the missing address, whatever its depth, so it cannot name the site's
files relative to itself as the other pages do. It has one `base` element with the site's
address, and no other page has one.

The output folder must be missing or empty. To build again, remove it first: the builder deletes
nothing and replaces nothing. It refuses any other folder and leaves it as it is. The folder may
not itself be a link, and its path may not contain `..`. If writing fails part-way, the builder
says that the folder is incomplete, and it must be removed before the next build.

## What it reads

The project's data on the pages comes from `docs/generated/codicil.json` and from nothing
else. The builder also reads `assets/MANIFEST.tsv` and the brand files that it copies. It
reads the stylesheet and the script, and copies them as they are. It reads the font files
that the stylesheet names and their licence, checks each against `fonts/MANIFEST.tsv`, and
then copies them. It also reads `text.json` and `NOTICE.md`. It renders `NOTICE.md` whole,
because the pages quote ECMA-335 and the augments document.

The pages link to the documents written by hand, such as `CHARTER.md` and `docs/process.md`,
at the commit given. The builder does not render or open them, so it cannot tell whether they
exist.

## The text of the pages

The builder holds titles, headings and labels, and one sentence: the line on the project's
status at the top of every page. Under an empty list it writes "None." or "No note."
`text.json` gives a name to every other full sentence on the pages that does not come from the
data: for example, what the first page says of the project, how a rule is read, and the notes
above a list. The build fails if a name is missing, or if the file has a name that the pages
never use.

The file is in this folder because the builder needs it here, but its words are not the
builder's. A change to `text.json` is a change to what the project says of itself. It is made
or approved by the lead and reviewed by the advisor before it is published, as the project's
other documents are ([`docs/process.md`](../docs/process.md), section 4). A review of the code
alone is not enough. Two of its texts repeat the repository's `README.md`: what the project is,
and why it exists. A test checks that each stands in the README word for word.

Each entry is a string or, where the pages show several strings, a list. For a note or a part
of the chart there are two strings in order: the words set in bold, and then the rest. Strings
follow the same conventions as in the data: paired backticks mark code. The only other markup
is a link, in the form `[label](address)`, to the data file or to a document that the first
page lists, with a heading of the document after a `#` if one is wanted. The document is a
file: the folder `docs/differences/`, which the first page also lists, cannot be linked. Two
texts take no markup, because they are shown where none can be: the words in the search box,
and what the script says when it finds nothing.

## The script and the search file

The pages work without the script. With it, a search box lists what it finds as you type, the
key `/` moves to the box, a list can be filtered, and the table of contents beside a long page
marks the section being read. Without it, a search box opens the page of identifiers. Light or
dark follows the reader's own setting; the script stores nothing and loads nothing from another
site.

The script loads one file, `search-index.js`, when a search box is first used. The builder makes
that file from the data. It holds the entries of the table below and nothing else of the data:
for each, its kind, its name, at most one field of the record beside the name, and its address.
A field goes in whole, without its marks. It also holds the notice from the data, because the
text can quote ECMA-335 and the augments document. And it carries, from `text.json`, what the
script says when it finds nothing: the script has no sentence of its own.

| Kind | Name | The field beside it |
|---|---|---|
| Instruction | each form of a family, but for the family's own name | the family's name |
| Rule | the family's name | its forms |
| Judgment | its name | `what` |
| Shared clauses | the group's name | `what` |
| Finding | its identifier | `summary` |
| Ruling | its identifier | `finding` |
| Convention | its identifier | `statement` |
| Section | its number, after the sign `§` | none |
| Clause | its name | `text` |
| Definition | its name | `defines` |
| Declaration | its name, unless it shares the entry of a definition | none |
| Augments | the heading | `area` |

A subject and a tree of a judgment have an address and no entry of their own. A search finds
the families of a subject, and the judgment and the clauses of a tree.

## What it checks

A build that fails a check names it on a line beginning `FAIL`, and writes nothing, unless the
failure is in the last check below, which reads what was written. It checks, among other
things, that:

- the data has exactly the fields that the builder knows;
- no string of the data or of `text.json` holds an unpaired surrogate, which JSON can
  represent and a page cannot;
- every reference in the data resolves, but for a section or a declaration that the data does
  not record, in the four fields that `OUTSIDE` in `build.py` lists;
- every link within the site leads to a file of the output, and to an anchor in it where it
  names one; no link is empty or stands inside another;
- the tags of each page close in order;
- no two records have the same address, with one exception: a definition and a declaration of
  the same name in the same file share an entry;
- in each string of the data (except the Lean text and the text of the notice) there is no
  line break, the backticks pair up, and every link is a link to a rule;
- `text.json` has each text that the pages show, once, and no other; each is a string or a list
  of the right number of strings, none blank and none with a line break; its backticks pair up,
  and its only links are to the data file or to a file among the documents that the first page
  lists; the two texts that are shown where no markup can be have none;
- every family of instructions appears in exactly one subject, and only once in it (the index
  of the rules is made from the subjects);
- the notice that the data file carries is the file `NOTICE.md`, character for character;
- each brand file that is copied has the size and the SHA-256 that the manifest gives;
- each colour in the stylesheet is one of the site's five permitted brand colours, or one of
  them at an opacity, or a `color-mix()` of two of them;
- the stylesheet names a file only in an `@font-face` rule for the site's typeface, and each
  such rule names a file of `fonts/`; the rule is a statement of the stylesheet itself, not
  inside the block of another rule or of `@media`, and it begins where every brace, square
  bracket and parenthesis before it is closed; in it only a space, a tab and a line ending
  count as white space;
- the text `url(`, in capitals or small letters, stands nowhere in the stylesheet but in
  those `@font-face` rules; it is looked for in the stylesheet as written, so a comment or a
  string that holds it fails the build too. The reason: an address written without quotation
  marks is the one place, besides a string, where CSS does not read `/*` as the opening of a
  comment, and the builder reads comments by a pattern that does not know it;
- each font file that the stylesheet names, and the licence, has the size and the SHA-256
  that `fonts/MANIFEST.tsv` gives;
- no other file of `fonts/` is copied;
- apart from those `@font-face` rules, the stylesheet holds only rules, and `@media` blocks of
  rules;
- the values in the stylesheet use only the functions and the plain words that `build.py`
  lists, none of which loads a file or names a colour;
- the block quotes of the notice page are those of `NOTICE.md`, word for word and in order;
- each page has one script element, which loads `site.js` by its relative address, and no
  other; no page holds a script written into it, or an attribute that runs code, and no other
  file of the output holds a script element;
- no page has a script, stylesheet, icon or image from another site, and no form sends anything
  to one;
- `404.html` has one `base` element, with the address given as `--base-url` and nothing else,
  and no link to an anchor on `404.html` itself, since the `base` element would send that link
  to the first page; no other page has a `base` element;
- no page or copied file holds `data`, `home` or `tmp` between two slashes, the start of a path
  on the building machine; no other form of path is looked for;
- two renderings of the same data are the same;
- each copied file, read back from the output folder, is the same as its original.

The brand's SVG files are copied as they are. The builder does not look in them for references
to other files. `scripts/check_assets.py` does that when someone runs it; the CI workflow
checks the brand files against their manifest only. It also runs this folder's tests and
builds the site.

The builder reads the stylesheet by patterns, not with a CSS parser. The checks of it are
there so that a change to the project's own stylesheet cannot make a page load a file
unnoticed. What they cannot read for certain, they refuse: an escape, for example, or the
text `url(` in a comment.

These checks are about the site. They say nothing about whether a rule reads the standard
correctly.
