#!/bin/sh
set -eu
cd -- "$(dirname -- "$0")"
LEAN="${LEAN:-lean}"
case "$("$LEAN" --version)" in
  'Lean (version 4.36.0,'*) ;;
  *) printf '%s\n' 'Use Lean 4.36.0 for this verification.' >&2; exit 1 ;;
esac
for f in lean/*.lean; do
  test -f "$f"
  audit=$("$LEAN" -DwarningAsError=true "$f")
  printf '%s\n' "$audit"
  if [ "$audit" != "$(cat AXIOMS.txt)" ]; then
    printf '%s\n' 'The Lean axiom audit differs from AXIOMS.txt.' >&2
    exit 1
  fi
done
