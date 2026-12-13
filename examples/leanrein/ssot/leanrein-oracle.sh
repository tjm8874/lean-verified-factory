#!/bin/sh
set -eu
test "$#" -eq 1
case "$1" in
  peer-batch|approval-batch) ;;
  *) exit 2 ;;
esac
trace="$FACTORY_TRACE/$1"
set -C
cat > "$trace.in"
lean --run "$FACTORY_SPEC/LeanRein/OracleCli.lean" "$1" < "$trace.in" > "$trace.out"
cat "$trace.out"
