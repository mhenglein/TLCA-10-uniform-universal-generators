#!/bin/sh
set -eu
cd "$(dirname "$0")"
rev=075d307f1acc50eb6585c66221867a56ddab7cd6
if [ ! -d source ]; then
  git clone --quiet --no-checkout https://github.com/Galuisss/double-fixed-points-and-uniform-universal-generators.git source
  git -C source checkout --quiet --detach "$rev"
fi
test "$(git -C source rev-parse HEAD)" = "$rev"
test -z "$(git -C source status --porcelain)"
export LEAN_NUM_THREADS=1
(cd source && lake build --wfail WeakCL.Occurrences)
lean --version | grep 'version 4.36.0,'
out=build/right-slot
mkdir -p "$out"
export LEAN_PATH="$PWD/$out:$PWD/source/.lake/build/lib/lean"
lean -DwarningAsError=true --root=../trace -o "$out/Rigidity.olean" ../trace/Rigidity.lean > "$out/Rigidity.log"
for mod in Budget Events SharedExecution Project Opaque RightSlot; do
  lean -DwarningAsError=true -o "$out/$mod.olean" "$mod.lean" > "$out/$mod.log" || { cat "$out/$mod.log"; exit 1; }
done
cat "$out/RightSlot.log"
for root in RightSlot.persist RightSlot.darkTail; do
  grep -Fqx "'$root' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/RightSlot.log"
done
echo "WeakCL $rev"
echo "PASS: Lean elaboration and axiom inventory for two ordinary SKI results"
