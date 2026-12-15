#!/bin/sh
# Focused audit. Does not modify the 794-root audit in verify.sh.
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
(cd source && lake build --wfail WeakCL.Occurrences) >/dev/null
lean --version | grep 'version 4.36.0,'
export PATH="$(lean --print-prefix)/bin:$PATH"
echo "WeakCL $rev"
out=build/terminal
mkdir -p "$out"
export LEAN_PATH="$PWD/$out:$PWD/source/.lake/build/lib/lean"
lean -DwarningAsError=true --root=../trace -o "$out/Rigidity.olean" ../trace/Rigidity.lean > "$out/Rigidity.log" ||
  { cat "$out/Rigidity.log"; exit 1; }
for m in Budget Events SharedExecution Project Opaque Prune Observation Align Visits Shield Compiler Detour Lift \
    BoundsExt Factors Signatures Nonerasing Ground Closing HeadBound Classification Choice Inert \
    InertTable Gate SpineTrace Boundary Controlled SpineSource Machine MachineRun MachineChecks \
    UnaryChoice Splice CarrierStream SpliceStrict HeadChoice Delay SharpStop SharpMachine Sharp \
    Carrier Silent Mixed Register Row RowPrint RowStage RowGuard RowCost RowTable RowResult PlugOnce \
    RightSlot TerminalProgram TerminalMonitor TerminalRows TerminalFactor TerminalExtract TerminalRaw \
    TerminalFinish TerminalFlight TerminalCall TerminalSimulation TerminalExit TerminalMarker \
    TerminalDescent TerminalPositive TerminalMachine TerminalResult TerminalCandidate \
    TerminalReadout TerminalControls \
    TerminalCoding TerminalColumn TerminalConcrete \
    TerminalPrimitive TerminalPrimitiveSKI TerminalBounded TerminalEvaluator \
    TerminalMatrix TerminalMatrixControls \
    TerminalNormalChain TerminalNormalShell TerminalNormalMatrix \
    TerminalNormalSize TerminalNormalControls \
    TerminalSyntax TerminalPaths TerminalUpper TerminalNumbers TerminalPathControls TerminalAudit; do
  lean -DwarningAsError=true -o "$out/$m.olean" "$m.lean" > "$out/$m.log" ||
    { cat "$out/$m.log"; exit 1; }
done
diff -u terminal-axioms.txt "$out/TerminalAudit.log"
cat "$out/TerminalAudit.log"
roots=$(awk '/^#print axioms /{print $3}' TerminalAudit.lean)
leanexport TerminalAudit -- $roots > "$out/terminal.ndjson"
python3 -B - "$out/terminal.ndjson" $roots <<'PY'
import json
from pathlib import Path
import sys

roots = set(sys.argv[2:])
names = {0: ""}
axioms, theorems = set(), set()
with open(sys.argv[1], encoding="utf-8") as stream:
    for line in stream:
        item = json.loads(line)
        if "in" in item:
            part = item.get("str", item.get("num"))
            value = part.get("str", part.get("i"))
            names[item["in"]] = (names[part["pre"]] + "." + str(value)).lstrip(".")
        if "thm" in item:
            theorems.add(names[item["thm"]["name"]])
        if "axiom" in item:
            axioms.add(names[item["axiom"]["name"]])

if len(roots) != 164 or roots - theorems:
    raise SystemExit(f"Unexpected theorem inventory, missing {roots - theorems}")
if axioms != {"propext", "Classical.choice", "Quot.sound"}:
    raise SystemExit(f"Unexpected axioms {axioms}")
# Syntax.lean proves normal_K directly by cases. The previous audit
# already lists every other upstream WeakCL name in these dependencies.
approved = {"WeakCL.normal_K"}
for file in ["weakcl.txt", "extension-names.txt", "choice-names.txt", "four-names.txt"]:
    approved.update(Path(file).read_text(encoding="utf-8").splitlines())
actual = {s for s in names.values() if s.startswith("WeakCL.")}
if actual - approved or len(actual) != 150:
    raise SystemExit(f"Check {len(actual)} upstream names, new {sorted(actual - approved)}")
expected = set(Path("terminal-names.txt").read_text(encoding="utf-8").splitlines())
if actual != expected:
    raise SystemExit(f"WeakCL names added {sorted(actual - expected)}, lost {sorted(expected - actual)}")
print(f"Verified {len(roots)} roots, {len(axioms)} axioms and {len(actual)} WeakCL names.")
PY
leanchecker --from-export "$out/terminal.ndjson"
nanoda_bin ../trace/nanoda.json < "$out/terminal.ndjson" > "$out/nanoda.log"
grep -E '^Checked [0-9]+ declarations with no errors$' "$out/nanoda.log"
