#!/bin/sh
# Give the library's checker one case from outside, and print what it answers.
#
#   scripts/check.sh CASE.json [--reading NAME] [--fuel N] [--visits N]
#
# It may be run from anywhere. It builds the library first, if it is not built. Standard output
# is one JSON document; what the build prints goes to standard error. docs/driver.md describes
# the case, the answer and the exit codes.
set -eu
unset CDPATH
CODICIL_CHECK_FROM=$PWD
export CODICIL_CHECK_FROM
cd "$(dirname "$0")/.."
scripts/tools.sh Ids Height Rows Follow Case
exec lake env lean --run Tools/Check.lean "$@"
