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
export LEAN_NUM_THREADS=2
(cd source && lake build --wfail WeakCL.Occurrences)
lean --version | grep 'version 4.36.0,'
prefix=$(lean --print-prefix)
export PATH="$prefix/bin:$PATH"
mkdir -p build
export LEAN_PATH="$PWD/build:$PWD/source/.lake/build/lib/lean"
lean -DwarningAsError=true --root=../trace -o build/Rigidity.olean ../trace/Rigidity.lean > build/Rigidity.log
for m in Budget Events SharedExecution Project Detour Lift Controls BoundsExt Factors Controlled Boundary Compiler Signatures Examples SpineTrace SpineSource Audit \
    Closing Ground HeadBound Opaque Prune Observation Align Visits Shield Nonerasing Classification ClassAudit \
    Choice Inert InertTable Gate Machine MachineRun MachineChecks UnaryChoice \
    ChoiceGround ChoiceGroundProfile ChoiceGroundAction ChoiceGroundChecks ChoiceAudit \
    Row RowPrint RowStage RowGuard RowCost RowTable RowResult RowChecks RowFixed DegreeBound DegreeAudit \
    SharpStop SharpMachine Sharp Splice SpliceStrict PlugOnce Mixed Pack Shadow HeadChoice Delay SharedExecutionSwitch Alphabet CarrierStream Carrier Silent Register Filtered SavedImage SavedStore SavedWalk SavedResult ClockColors ClockBox ClockResult Pending Profiles Period \
    SparseReset SparseOrbit SparseWord SparseChecks ReadPath ReadCover ReadCut ReadChecks ReadFresh ReadPositions \
    ListRetention ListLift ListClasses ListPrefix ListDisplay ListRecover ListChecks \
    Mask MaskShift MaskCount MaskChecks Directed DirectedPath DirectedChecks DirectedTable \
    SelectorSingle SelectorChain SelectorRestore SelectorChecks \
    SelectedLabel SelectedPrefix SelectedControls OldSteps FourAudit; do
  lean -DwarningAsError=true -o "build/$m.olean" "$m.lean" > "build/$m.log" || { cat "build/$m.log"; exit 1; }
done
cat build/Rigidity.log build/Lift.log
roots="RankProof.contextRank RankProof.markerBound RankProof.noSK RankProof.noSKI Trace.firstBound Trace.detour"
for root in $roots; do
  grep -Fqx "'$root' depends on axioms: [propext, Classical.choice, Quot.sound]" build/Rigidity.log build/Lift.log
done
leanexport Lift -- $roots > build/weak.ndjson
python3 dependencies.py build/weak.ndjson
# Audit the original proof separately, then replay the shared dependencies only once.
diff -u extension-axioms.txt build/Audit.log
cat build/Audit.log
extra=$(awk -F"'" '{print $2}' extension-axioms.txt)
leanexport Audit -- $roots $extra > build/full.ndjson
python3 dependencies.py build/full.ndjson --extensions
diff -u class-axioms.txt build/ClassAudit.log
cat build/ClassAudit.log
classification=$(awk -F"'" '{print $2}' class-axioms.txt)
leanexport ClassAudit -- $roots $extra $classification > build/class.ndjson
python3 dependencies.py build/class.ndjson --classification
diff -u choice-axioms.txt build/ChoiceAudit.log
cat build/ChoiceAudit.log
choice=$(awk -F"'" '{print $2}' choice-axioms.txt)
leanexport ChoiceAudit -- $roots $extra $classification $choice > build/choice.ndjson
python3 dependencies.py build/choice.ndjson --choice
diff -u degree-axioms.txt build/DegreeAudit.log
cat build/DegreeAudit.log
degree=$(awk -F"'" '{print $2}' degree-axioms.txt)
leanexport DegreeBound -- $degree > build/degree-only.ndjson
python3 dependencies.py build/degree-only.ndjson --degree-only
leanexport DegreeAudit -- $roots $extra $classification $choice $degree > build/degree.ndjson
python3 dependencies.py build/degree.ndjson --degree
diff -u four-axioms.txt build/FourAudit.log
cat build/FourAudit.log
four=$(awk -F"'" '{print $2}' four-axioms.txt)
leanexport FourAudit -- $roots $extra $classification $choice $degree $four > build/four.ndjson
python3 dependencies.py build/four.ndjson --four
leanchecker --from-export build/four.ndjson
nanoda_bin ../trace/nanoda.json < build/four.ndjson > build/nanoda.log
cat build/nanoda.log
grep -Eq '^Checked [0-9]+ declarations with no errors$' build/nanoda.log
