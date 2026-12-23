#!/bin/sh
# Build the library, then compile the modules under Tools/ that are named as arguments, in
# their order, so that a tool can import them. They are not part of the library, and Lake does
# not build them: the compiled files go beside those of the library, where Lean looks for them.
#
# Run by scripts/docs.sh and scripts/check.sh:  scripts/tools.sh MODULE...
# Everything it prints goes to standard error.
set -eu
unset CDPATH
cd "$(dirname "$0")/.."
lake build Codicil >&2
out=.lake/build/lib/lean/Tools
mkdir -p "$out"
for module in "$@"; do
  # Written under another name first, so that a run beside this one never reads half a file.
  lake env lean -o "$out/$module.$$.tmp" "Tools/$module.lean" >&2
  mv "$out/$module.$$.tmp" "$out/$module.olean"
done
