#!/bin/sh
# Build the library, then run the audit: `#print axioms` on every theorem, and
# the checks for constructs the project does not allow. Writes the report to
# docs/generated/axiom-audit.txt and exits non-zero if the audit fails.
#
# Run from the repository root:  scripts/audit.sh
set -eu
cd "$(dirname "$0")/.."
mkdir -p docs/generated
lake build Codicil
if lake env lean Tools/Audit.lean > docs/generated/axiom-audit.txt; then
  tail -n 2 docs/generated/axiom-audit.txt
else
  cat docs/generated/axiom-audit.txt
  exit 1
fi
