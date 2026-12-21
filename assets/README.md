<p>
  <a href="../README.md">
    <picture>
      <source media="(prefers-color-scheme: dark)" srcset="logo/codicil-lockup-horizontal-dark.svg">
      <img src="logo/codicil-lockup-horizontal.svg" alt="Codicil" width="248">
    </picture>
  </a>
</p>

# Codicil brand assets

> **TL;DR:** The Codicil logo, icons and banners. Pick a file from the table below and
> use it exactly as it is. On dark backgrounds, use the `-dark` version if there is
> one. The name, the logo and the files in this folder are under the repository's
> licence, MIT OR Apache-2.0.

Every image comes as SVG and PNG unless noted.

![The Codicil brand sheet: the symbol, the lockups, the palette, the typeface and the rules of use](brand/codicil-brand-sheet.png)

## Which file to use where

| Use | File |
|---|---|
| Documentation site header | `logo/codicil-lockup-horizontal.svg` (`logo/codicil-lockup-horizontal-dark.svg` on dark headers) |
| Documentation site favicon | `icon/favicon.ico` (`icon/favicon-dark.ico` for dark browser themes) |
| Home-screen icon (iOS) | `icon/apple-touch-icon-180.png` |
| Maskable icon (artwork runs to the edges) | `icon/codicil-maskable-512.png` |
| NuGet package icon | `icon/codicil-icon-128.png` |
| Rust documentation | `icon/codicil-icon-128.png` as the logo, `icon/codicil-icon-32.png` as the favicon |
| GitHub social preview (repository settings) | `social/codicil-github-social-preview-1280x640.png` |
| README banner | `readme/codicil-readme-banner-1280x640.png` |
| Profile picture | `icon/codicil-profile-1024.png` |
| Link previews | `social/codicil-docs-open-graph-1200x630.png`, `social/codicil-link-card-1200x630.png` |
| LinkedIn cover, social header | `social/codicil-linkedin-cover-1128x191.png`, `social/codicil-social-header-1500x500.png` |
| Talks | `slides/codicil-slide-title-background-1920x1080.png`, `slides/codicil-slide-content-background-1920x1080.png` |
| The logo in other places | `logo/`: the symbol, the wordmark (the name as lettering), and the lockups that combine them: horizontal, stacked, and horizontal with the tagline |
| One colour only | `logo/*-mono-ink` (dark ink) and `logo/*-mono-white` |
| 32 px and below | `logo/codicil-symbol-simple-16.png` and `logo/codicil-symbol-simple-32.png`: the reduced drawing of the symbol |
| Master drawings | `source/`: SVG on a 512 px square canvas |
| The brand sheet | `brand/codicil-brand-sheet` (SVG, PNG, PDF) |

Logo PNG files come at base size and at twice that (`@2x`). The two `.ico` files hold
the 16, 32 and 48 px PNG files unchanged; `scripts/pack_favicon.py` packs them.

## Palette

As printed on the brand sheet:

| Name | Hex | Role |
|---|---|---|
| Paper | `#FAF4E9` | Light ground |
| Ink | `#261E1A` | Dark ground / mono ink |
| Wax red | `#92352D` | Light-mode accent |
| Warm red | `#F09B88` | Dark-mode accent |
| Board | `#EDE5D8` | Supporting ground |
| White | `#FFFFFF` | Mono white only |

## Type

The brand sheet names the typeface as Newsreader: Medium, with Medium Italic for "cil",
and Regular for the tagline. Newsreader is under the SIL Open Font License 1.1. In
these files all lettering is converted to outlines, so no font is needed to use them.
The tagline reads "A formal reading of CIL verification".

## Usage in brief

- Use the files as they are. Do not redraw, recolour, stretch or re-export them.
- Clear space, from the brand sheet: half the height of the symbol, measured on the
  visible mark, not its frame. Leave that space around the stacked lockup, and between
  the symbol and the tallest ascender (an ascender is the stroke of a letter such as
  *d* or *l* that rises above the others).
- Small sizes, from the brand sheet: use the full symbol at 48 px and above, and the
  reduced drawing at 16 and 32 px. The sheet also says: "Below 32 px, use the symbol
  on its own."

## Names

- Lower case words joined by hyphens, starting with `codicil-`. Two exceptions keep the
  names tools expect: `favicon…` and `apple-touch-icon-…`.
- No colour suffix (no `-dark`, `-mono-ink` or `-mono-white`): for light backgrounds.
  `-dark`: for dark backgrounds.
- `-mono-ink` and `-mono-white`: one colour.
- A size in a name is the PNG's pixel size, such as `-512` or `-1280x640`.
- `@2x`: a PNG at twice the size of its SVG.

## Checks

`MANIFEST.tsv` lists every file in this folder with its size in bytes, its SHA-256 and,
for PNG files, its pixel size. From the repository root:

```
python3 scripts/check_manifest.py assets
python3 scripts/check_assets.py assets --installed
```

The first fails if any file is missing, changed or not listed. The second runs the
brand standard's checks on every file.

## Licence

The Codicil name and logo, and the files in this folder, are under the licence of this
repository: MIT OR Apache-2.0.
