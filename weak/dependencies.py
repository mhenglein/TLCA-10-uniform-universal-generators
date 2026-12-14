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
expected = set(pathlib.Path("weakcl.txt").read_text(encoding="utf-8").splitlines())
if sys.argv[2:] in (["--extensions"], ["--classification"], ["--choice"], ["--degree"], ["--four"]):
    inventory = pathlib.Path("extension-axioms.txt").read_text(encoding="utf-8").splitlines()
    roots.update(line.split("'")[1] for line in inventory)
    if len(roots) != 75:
        sys.exit("Expected 6 original and 69 additional distinct roots")
    expected.update(pathlib.Path("extension-names.txt").read_text(encoding="utf-8").splitlines())
if sys.argv[2:] in (["--classification"], ["--choice"], ["--degree"], ["--four"]):
    classification = pathlib.Path("class-axioms.txt").read_text(encoding="utf-8").splitlines()
    roots.update(line.split("'")[1] for line in classification)
    if len(roots) != 118:
        sys.exit("Expected 75 earlier and 43 classification roots")
    # The classification needs no additional upstream names.
if sys.argv[2:] in (["--choice"], ["--degree"], ["--four"]):
    choice = pathlib.Path("choice-axioms.txt").read_text(encoding="utf-8").splitlines()
    roots.update(line.split("'")[1] for line in choice)
    if len(roots) != 181:
        sys.exit("Expected 118 earlier and 63 choice roots")
    expected.update(pathlib.Path("choice-names.txt").read_text(encoding="utf-8").splitlines())
if sys.argv[2:] in (["--degree"], ["--four"], ["--degree-only"]):
    if sys.argv[2:] == ["--degree-only"]:
        roots = set()
        expected = {"WeakCL.Star", "WeakCL.Star.cons", "WeakCL.Star.refl", "WeakCL.Star.rec",
                    "WeakCL.Star.map", "WeakCL.Star.single", "WeakCL.Star.trans"}
    size = len(roots)
    degree = pathlib.Path("degree-axioms.txt").read_text(encoding="utf-8").splitlines()
    roots.update(line.split("'")[1] for line in degree)
    if len(roots) != size + 47:
        sys.exit("Expected 47 additional degree roots")
if sys.argv[2:] == ["--four"]:
    expected.update(pathlib.Path("four-names.txt").read_text(encoding="utf-8").splitlines())
    four = pathlib.Path("four-axioms.txt").read_text(encoding="utf-8").splitlines()
    roots.update(line.split("'")[1] for line in four)
    if len(roots) != 794:
        sys.exit("Expected 228 earlier and 566 four-symbol roots")
if missing := roots - theorems:
    sys.exit(f"Missing theorem roots: {sorted(missing)}")
if axioms != {"Classical.choice", "Quot.sound", "propext"}:
    sys.exit(f"Unexpected axioms: {sorted(axioms)}")
actual = {s for s in names.values() if s.startswith("WeakCL.")}
if actual != expected:
    sys.exit(f"Review changed WeakCL names: {sorted(actual ^ expected)}")
print(f"Verified {len(roots)} roots, {len(axioms)} axioms and {len(actual)} WeakCL names.")
