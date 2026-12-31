# Notice: text quoted from ECMA-335 and from the .NET runtime's augments document, and the typeface of the documentation site

This repository is a commentary on ECMA-335, *Common Language Infrastructure (CLI)*,
6th edition, June 2012. It quotes sentences, list items and table entries of that
standard, in order to say exactly which text each rule and each finding rests on. A
finding records a place where the standard is silent, ambiguous or in conflict with
itself.

**Where the quotations are.** They are in the source citations and findings under
`Codicil/`; in the pages and the data file generated from them under `docs/generated/`,
and in the documentation site, which is built from that data file; in the documents under
`docs/`; in `DIFFERENCES.md` and `RULINGS.md`; and in files under `observations/` and
`authoring/`. Each quotation is set in quotation marks and is given with
its partition and section of ECMA-335. Quoted text is reproduced as it stands in the
standard. A quotation may be a continuous part of a sentence, given without ellipses;
where words inside a quotation are left out, an ellipsis marks the place.

**Copyright and licence of the quoted standard.** The quoted text is © 2012 Ecma
International. It is reproduced under the Copyright License and Disclaimer printed in
the standard. That licence is given in full below, as it requires. The licences of
this repository, MIT and Apache-2.0, cover the work of this project. They do not cover
the quoted text of the standard.

The standard itself is not redistributed here. [`SOURCES.md`](SOURCES.md) says where
to get it.

## The standard's copyright notice, licence and disclaimer

The following is reproduced from page i of ECMA-335, 6th edition, June 2012.

> "COPYRIGHT NOTICE
>
> © <2012> Ecma International
>
> This document may be copied, published and distributed to others, and certain
> derivative works of it may be prepared, copied, published, and distributed, in whole
> or in part, provided that the above copyright notice and this Copyright License and
> Disclaimer are included on all such copies and derivative works. The only derivative
> works that are permissible under this Copyright License and Disclaimer are:
>
> (i) works which incorporate all or portion of this document for the purpose of
> providing commentary or explanation (such as an annotated version of the document),
>
> (ii) works which incorporate all or portion of this document for the purpose of
> incorporating features that provide accessibility,
>
> (iii) translations of this document into languages other than English and into
> different formats and
>
> (iv) works by making use of this specification in standard conformant products by
> implementing (e.g. by copy and paste wholly or partly) the functionality therein.
>
> However, the content of this document itself may not be modified in any way,
> including by removing the copyright notice or references to Ecma International,
> except as required to translate it into languages other than English or into a
> different format.
>
> The official version of an Ecma International document is the English language
> version on the Ecma International website. In the event of discrepancies between a
> translated version and the official version, the official version shall govern.
>
> The limited permissions granted above are perpetual and will not be revoked by Ecma
> International or its successors or assigns.
>
> This document and the information contained herein is provided on an "AS IS" basis
> and ECMA INTERNATIONAL DISCLAIMS ALL WARRANTIES, EXPRESS OR IMPLIED, INCLUDING BUT
> NOT LIMITED TO ANY WARRANTY THAT THE USE OF THE INFORMATION HEREIN WILL NOT INFRINGE
> ANY OWNERSHIP RIGHTS OR ANY IMPLIED WARRANTIES OF MERCHANTABILITY OR FITNESS FOR A
> PARTICULAR PURPOSE."

## The augments document

Headings and sentences are also quoted from `Ecma-335-Augments.md`, the ECMA-335
augments document of the .NET runtime project (dotnet/runtime), at commit
`1da9846aeb987b062282a73d195742c2b7ce1cbd`. At that commit the .NET runtime project is
under the MIT License, and the quotations are reproduced under that licence. The
licence's notice follows, as the licence requires. The licences of this repository do
not cover the quoted text.

> The MIT License (MIT)
>
> Copyright (c) .NET Foundation and Contributors
>
> All rights reserved.
>
> Permission is hereby granted, free of charge, to any person obtaining a copy
> of this software and associated documentation files (the "Software"), to deal
> in the Software without restriction, including without limitation the rights
> to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
> copies of the Software, and to permit persons to whom the Software is
> furnished to do so, subject to the following conditions:
>
> The above copyright notice and this permission notice shall be included in all
> copies or substantial portions of the Software.
>
> THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
> IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
> FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
> AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
> LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
> OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
> SOFTWARE.

## The typeface of the documentation site

The documentation site is set in Newsreader, a typeface by Production Type. Four of its
font files are under `site/fonts/` in this repository, and the site serves them:
`Newsreader16pt-Regular.woff2`, `Newsreader16pt-Italic.woff2`,
`Newsreader16pt-Medium.woff2` and `Newsreader16pt-SemiBold.woff2`. They come from the
repository productiontype/Newsreader on GitHub, at commit
`cfcb4f7af0e52c25e8df2a2431814c8e5fe2e155`, and are unchanged. They are under the SIL Open
Font License, Version 1.1, and not under the licences of this repository. The full text of
that licence is in `site/fonts/OFL.txt`, and the site serves it beside the fonts. Their
copyright notice reads: Copyright 2020 The Newsreader Project Authors
(`http://github.com/productiontype/Newsreader`).
