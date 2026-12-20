#!/bin/sh
# Build the library, then generate the rule documentation under docs/generated/
# from the rules: one page per instruction family, an index by section of the
# standard, an index by finding, and the definitions the rules use.
#
# Run from the repository root:  scripts/docs.sh
set -eu
cd "$(dirname "$0")/.."
lake build Codicil
# Pages are regenerated from scratch, so that a removed family leaves no page.
rm -rf docs/generated/rules
rm -f docs/generated/README.md docs/generated/by-section.md \
  docs/generated/by-finding.md docs/generated/definitions.md docs/generated/rules.md
mkdir -p docs/generated
lake env lean Tools/GenDocs.lean
