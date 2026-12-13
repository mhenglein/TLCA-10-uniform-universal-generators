#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean --version | grep 'version 4.36.0,'
export PATH="$(lean --print-prefix)/bin:$PATH"
export LEAN_NUM_THREADS=2
temp=$(mktemp -d "${TMPDIR:-/tmp}/TLCA-10-trace.XXXXXXXX")
trap 'rm -rf "$temp"' EXIT
export LEAN_PATH="$temp"
lean -DwarningAsError=true -o "$temp/Rigidity.olean" Rigidity.lean > "$temp/audit"
cat "$temp/audit"
for root in Trace.firstBound Trace.detour; do
  grep -Fqx "'$root' depends on axioms: [propext, Classical.choice, Quot.sound]" "$temp/audit"
done
leanexport Rigidity -- Trace.firstBound Trace.detour > "$temp/proofs"
leanchecker --from-export "$temp/proofs"
nanoda_bin nanoda.json < "$temp/proofs" > "$temp/nanoda"
cat "$temp/nanoda"
grep -Eq '^Checked [0-9]+ declarations with no errors$' "$temp/nanoda"
