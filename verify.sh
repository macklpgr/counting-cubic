#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p tmp
export TMPDIR="$PWD/tmp" PYTHONHASHSEED=0
test -z "$(printenv PYTHONOPTIMIZE || :)" || { echo "Unset PYTHONOPTIMIZE first"; exit 1; }
export LEAN_NUM_THREADS=1
cd checks
python3 -V
for file in bounds audit margins assembly routes check rotations exchange_check separate; do
    nice -n 12 python3 -B "$file.py"
done
if test "$#" -gt 0 && test "$1" = "--python"; then exit; fi
lean --version
scratch=$(mktemp -d "$TMPDIR/lean.XXXXXX")
trap 'rm -f "$scratch/EvenPowers.olean"; rmdir "$scratch"' EXIT
export LEAN_PATH="$scratch:${LEAN_PATH:-}"
nice -n 12 lean -j1 -o "$scratch/EvenPowers.olean" EvenPowers.lean
for file in Junction Mixing DartCut Counting PivotBalls Inverse Backwards; do
    nice -n 12 lean -j1 "$file.lean"
done
