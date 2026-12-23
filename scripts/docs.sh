#!/bin/sh
# Build the library, then generate the rule documentation under docs/generated/
# from it. The generator first writes one data file, codicil.json, and then
# renders every page from that file: one page per instruction family, one per
# group of shared clauses, one for each judgment on a whole method, the indexes, and RULINGS.md at
# the repository root.
#
# Run from the repository root:  scripts/docs.sh
set -eu
cd "$(dirname "$0")/.."
scripts/tools.sh Ids
# Pages are regenerated from scratch, so that a removed family leaves no page.
rm -rf docs/generated/rules docs/generated/groups docs/generated/judgments
rm -f docs/generated/codicil.json docs/generated/README.md \
  docs/generated/by-section.md docs/generated/by-finding.md \
  docs/generated/definitions.md docs/generated/rulings.md \
  docs/generated/augments.md docs/generated/rules.md RULINGS.md
mkdir -p docs/generated
lake env lean Tools/GenDocs.lean
