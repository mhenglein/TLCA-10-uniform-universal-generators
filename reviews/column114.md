# The fixed reader in the restricted SKI proof

[Issue 114](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/114) · [Proof revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/3fb2d406d3abfe164ab37fdb3cf7a761a1e15b8a) · [Reader and replay evidence](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/ea111ea056abf7d67ac899b6f14de969650ce124) · [Earlier audit](pattern113.md)

## What changed

* [Coding](../weak/TerminalCoding.lean#L7-L53) proves p(j,m)+1 = 2ʲ(2m+1) and both inverse identities, then instantiates the fields of `Terminal.Codes`. These are the same triples as in [§42](../four/four.pdf#page=132).
* [The machine semantics](../weak/TerminalMachine.lean#L13-L29) specify a finite forward run. On halt the second stack must be exactly the output. The first stack and the halt bit do not contribute. Inputs are unary on the right. The [programs](../weak/TerminalColumn.lean#L12-L41) use only digits zero and one in the existing five-digit model.
* [The proof](../weak/TerminalColumn.lean#L67-L147) transfers pairs with an arbitrary existing left stack. It preserves the delimiter until the correct exit and counts the odd layers. The result is three universal statements. These supply the first projection, second projection and column, with no input bounds or machine hypotheses.
* [The specialization](../weak/TerminalConcrete.lean) fixes a closed source before choosing R, its evaluator A, the row, hole count and target. The pattern depends only on row and count. The four equivalences need the single run specification that A computes the required value on every input. They use C109's literal syntax and its two different arities unchanged. The arithmetic hierarchy argument remains on paper.

## Replay on 15 December 2026

The [clean public clone](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/tree/3fb2d406d3abfe164ab37fdb3cf7a761a1e15b8a) had neither upstream sources nor compiled files. From the repository root run `./weak/verify-terminal.sh`. The script fetched [Peng's pinned source](https://github.com/Galuisss/double-fixed-points-and-uniform-universal-generators/tree/075d307f1acc50eb6585c66221867a56ddab7cd6) at `075d307f1acc50eb6585c66221867a56ddab7cd6`. We used Lean 4.36.0, one thread, Git, Python 3.12.5, Lake, leanexport, leanchecker and Nanoda on macOS arm64. The clone remained clean.

**PASS.** Both kernels replayed 3,175 declarations. A separate inventory comparison checked all [54 theorem roots](../weak/TerminalAudit.lean), all [150 upstream names](../weak/terminal-names.txt), all previous public theorem dependencies and the unchanged 42 earlier axiom lists. The first eight new roots use propext and Quot.sound. The last four also use Classical.choice. The [exact lists](../weak/terminal-axioms.txt) and [clean output](../results/terminal-column.log) are saved. No dependencies of the 794-root weak audit or lambda audit changed.

| Artifact | SHA-256 |
| --- | --- |
| Clean standard output | `cf43be7aa1c52f4d0139e420ed48738ab0ecd0e6fe07e50f97f96cca8fdb0586` |
| Incremental and clean export | `306fc93550c54bc0a3f0558210f93459d96fcc3c3123e968faf53b0989143dab` |

A preliminary manual export failed when a shell passed all root names as one argument. Its output had zero roots and was rejected. Supplying individual names, as the repository script does, gave the same export as the clean run. This involved no axiom or proof change.

[E114](../experiments/records/E114.md) reads the Lean table and checks its bounded runs against integer factorization. It caught a wrong output stack, an incorrect counter digit and an unremoved separator in three mutated tables. The finite test and the Lean induction are separate checks.

## Independent paper reading

A separate Codex reader started with the original problem and read §§42 and 44 without Lean or previous reviews. The [reviewed text](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/b3b39851daeb69ec8e7fd51fb90877990f275722/four/four.tex) passed. The reader confirmed both invariants, the entry points, the 24 addresses, the full 571 example and the difference between the fixed generator and the varying ordinary input M. No mathematical correction was requested.

The [clarified text](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/9c2fe1e85947324a1d43befa5d3ecb6297373ea3/four/four.pdf#page=147) implements the two clarity suggestions. It now names the generator `X_*` explicitly and displays the stack after pushing the two digits. The displayed order is 1 followed by c+1 zeros, with the last pushed digit on top. This clarification affected only page 147.

## Independent formal reading

**PASS.** A different Codex reader inspected [the proof](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/3fb2d406d3abfe164ab37fdb3cf7a761a1e15b8a), its dependencies and the original quantifiers, and matched [the experiment](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/ea111ea056abf7d67ac899b6f14de969650ce124/experiments/column.py) to the literal instruction table. The reader confirmed that the program can return the first coordinate, second coordinate and column, including the odd return through 16–22. The witness source is independent of A, R and Q. The single machine premise in each specialized equivalence is exactly the value run, with a decidable relation. The review did not use a separate build.

The reader requested that §43 distinguish its old 42-root run from the enlarged check. It now identifies the historical run explicitly. Section 42.10 retains the original pinned proof and points to §44.1, which links the 54-root run.

**Scope disagreement.** The formal reader suggested keeping A114 active until the value program is also supplied. The [opening scope](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/114) and [plan](../research/approaches/A114.md) specifically set the value program aside. The reader did not identify an unproved reader claim. I mark the fixed reader complete and keep the separate [value compiler](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/115) open. C114 carries the exact remaining premise.

## Experiment protocol correction

The first clean reproduction at [11238a5](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/11238a5e75d52fc7cbcb57582c3b1f13f0982c14) rejected the new experiment despite its successful comparisons. Its last line was plain text. The registry runner requires one JSON object with a status and summary on the final line. The fix changes only the report format. Running the exact registered command through `scripts/experiments.py`'s executor now yields PASS and matches the [retained log](../results/column.log) byte for byte. The [experiment record](../experiments/records/E114.md) includes the revised hashes. The Lean sources and publication artifacts were unchanged.
