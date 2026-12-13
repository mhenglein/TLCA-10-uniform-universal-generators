#!/bin/sh
# Run from a directory containing Branch.lean and Check.lean.
set -eu
cd "$(dirname "$0")"
rev=075d307f1acc50eb6585c66221867a56ddab7cd6
if [ ! -d source ]; then
  git clone --quiet --no-checkout https://github.com/Galuisss/double-fixed-points-and-uniform-universal-generators.git source
  git -C source checkout --quiet --detach "$rev"
fi
test "$(git -C source rev-parse HEAD)" = "$rev"
test -z "$(git -C source status --porcelain)"
export LEAN_NUM_THREADS=2
(cd source && lake build --wfail Uniform)
export LEAN_PATH="$PWD:$PWD/source/.lake/build/lib/lean"
lean --version | grep 'version 4.36.0,'
# Elan may provide only the lean and lake shims. Use the selected release for replay.
prefix=$(lean --print-prefix)
export PATH="$prefix/bin:$PATH"
lean -DwarningAsError=true -o Branch.olean Branch.lean > Branch.audit
lean -DwarningAsError=true -o Check.olean Check.lean > Check.audit
cat Branch.audit Check.audit
for name in sharedStage cycle both; do
  grep -Fqx "'Branch.$name' depends on axioms: [propext, Quot.sound]" Branch.audit Check.audit
done
leanexport Check -- Branch.cycle Branch.sharedStage Branch.both > audit.ndjson
leanchecker --from-export audit.ndjson
nanoda_bin nanoda.json < audit.ndjson > nanoda.audit
cat nanoda.audit
grep -Eq "^Checked [0-9]+ declarations with no errors$" nanoda.audit
