#!/bin/sh
# Test the command-line driver: run every line of tests/check/cases.txt, and compare the exit
# code and the output with what is expected. A line gives a name, the exit code and the
# arguments of scripts/check.sh. The output expected is in tests/check/expected/, byte for byte,
# with the word COMMIT in the place of the commit. The commit is compared by itself: it must be
# the one that git gives, or `unknown` where this folder is not the root of a git checkout.
#
#   scripts/check_tests.sh
#
# A test shows that the driver gives what its author expected. It proves nothing.
set -eu
unset CDPATH
cd "$(dirname "$0")/.."
scripts/tools.sh Ids Height Rows Follow Case
tests=tests/check
mkdir -p .lake
work=$(mktemp -d "$PWD/.lake/check_tests.XXXXXX")
trap 'rm -rf "$work"' EXIT
trap 'exit 1' HUP INT TERM
commit=unknown
if [ -z "$(git rev-parse --show-cdup 2>/dev/null || echo none)" ]; then
  commit=$(git rev-parse HEAD)
fi
CODICIL_CHECK_FROM=$PWD/$tests
export CODICIL_CHECK_FROM

passed=0
failed=0
fail() {
  echo "FAIL $1"
  failed=$((failed + 1))
}

# compare NAME CODE EXPECTED-CODE: the output is in $work/out.
compare() {
  sed 's/^  "commit": "[^"]*"$/  "commit": "COMMIT"/' "$work/out" > "$work/masked"
  if [ "$2" != "$3" ]; then
    fail "$1: exit code $2, and $3 is expected"
  elif ! grep -qxF "  \"commit\": \"$commit\"" "$work/out"; then
    fail "$1: the commit printed is not $commit"
  elif ! diff -u "$tests/expected/$1.json" "$work/masked" > "$work/diff" 2>&1; then
    fail "$1: another output"
    cat "$work/diff"
  else
    passed=$((passed + 1))
  fi
}

grep -v '^#' "$tests/cases.txt" > "$work/cases"
while read -r name code arguments; do
  status=0
  # The arguments are split at spaces on purpose: none has a space in it.
  # shellcheck disable=SC2086
  lake env lean --run Tools/Check.lean $arguments > "$work/out" < /dev/null || status=$?
  compare "$name" "$status" "$code"
done < "$work/cases"

# scripts/check.sh itself, from another folder, with a relative path and one from the root.
first=$(head -n 1 "$work/cases")
name=${first%% *}
rest=${first#* }
code=${rest%% *}
case=${rest#* }
script=$PWD/scripts/check.sh
root=$PWD
for path in "$case" "$root/$tests/$case"; do
  status=0
  (cd "$tests" && env -u CODICIL_CHECK_FROM "$script" "$path") \
    > "$work/out" 2> "$work/err" < /dev/null || status=$?
  compare "$name" "$status" "$code"
done

# The same, with a space in the path of the case.
cp "$tests/$case" "$work/a case.json"
status=0
(cd "$work" && env -u CODICIL_CHECK_FROM "$script" "a case.json") \
  > "$work/out" 2> "$work/err" < /dev/null || status=$?
compare "$name" "$status" "$code"

# A case or an expected output that no line names is never compared.
for file in "$tests"/*.json; do
  base=${file##*/}
  grep -qE "^[^ ]+ [0-9]+ (.* )?$base( |\$)" "$work/cases" || fail "$file: no line of cases.txt names it"
done
for file in "$tests"/expected/*.json; do
  base=${file##*/}
  grep -q "^${base%.json} " "$work/cases" || fail "$file: no line of cases.txt has this name"
done

echo "check_tests: $passed passed, $failed failed"
[ "$failed" -eq 0 ]
