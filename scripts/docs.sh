#!/bin/sh
# Build the library, then generate docs/generated/rules.md from the rules. The
# generator also checks the form of the rules and exits non-zero if a rule is
# not in the agreed form.
#
# Run from the repository root:  scripts/docs.sh
set -eu
cd "$(dirname "$0")/.."
mkdir -p docs/generated
lake build Codicil
lake env lean Tools/GenDocs.lean > docs/generated/rules.md.tmp
mv docs/generated/rules.md.tmp docs/generated/rules.md
echo "wrote docs/generated/rules.md"
