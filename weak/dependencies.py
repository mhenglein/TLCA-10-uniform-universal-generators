"""Compare the transitive proof export against the reviewed WeakCL inventory."""
import json
import pathlib
import sys

names = {0: ""}
theorems = set()
axioms = set()
with open(sys.argv[1], encoding="utf-8") as stream:
    for line in stream:
        item = json.loads(line)
        if "in" in item:
            part = item["str"] if "str" in item else item["num"]
            value = part["str"] if "str" in part else part["i"]
            names[item["in"]] = (names[part["pre"]] + "." + str(value)).lstrip(".")
        if "thm" in item:
            theorems.add(names[item["thm"]["name"]])
        if "axiom" in item:
            axioms.add(names[item["axiom"]["name"]])

roots = {"RankProof.noSK", "RankProof.noSKI", "RankProof.contextRank",
         "RankProof.markerBound", "Trace.detour", "Trace.firstBound"}
if missing := roots - theorems:
    sys.exit(f"Missing theorem roots: {sorted(missing)}")
if axioms != {"Classical.choice", "Quot.sound", "propext"}:
    sys.exit(f"Unexpected axioms: {sorted(axioms)}")
actual = {s for s in names.values() if s.startswith("WeakCL.")}
expected = set(pathlib.Path("weakcl.txt").read_text(encoding="utf-8").splitlines())
if actual != expected:
    sys.exit(f"Review changed WeakCL names: {sorted(actual ^ expected)}")
print(f"Verified {len(roots)} roots, {len(axioms)} axioms and {len(actual)} WeakCL names.")
