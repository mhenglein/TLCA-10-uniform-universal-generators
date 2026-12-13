# Review of the finite-system classification

13 December 2026. Internal AI reviews for [C010](../research/claims/C010.md), [C011](../research/claims/C011.md), [C012](../research/claims/C012.md) and [C013](../research/claims/C013.md). The two principal readers started independently, without the working conversation. The formal reader did not rely on the paper. The paper reader did not open Lean. Neither reader ran the kernel checks.

## Definitions and Lean

A read-only formal reviewer audited the [proof at 4166a90](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/4166a90e942b43065b4cbcd2086602be95d31676) and log at 9a06120 against Statman's statement and the earlier finite grammar. The verdict was that the proof covers exactly the stated deterministic model. The following points were checked.

- A source and pattern are chosen before the closed target. The filled pattern can be open. Nonempty use allows a bare or repeated hole. [proper_iff](../weak/Classification.lean#L39-L58) proves the equivalent version with one hole under an application, including closed witnesses whenever a symbol exists. Empty signatures only work vacuously with an open source.
- Rule firing is literal substitution into an unconditional body. The last parameter is index zero. Application transports steps on either side. [simulate](../weak/Compiler.lean#L209-L228) is forward only. Neither conversion nor reflection supplies a path.
- [HeadBound](../weak/HeadBound.lean) produces one bound at the chosen address, independent of individual path lengths. The contradiction uses exactly the index at the bound. An arbitrary child of a terminating term need not terminate.
- [uniform_ground](../weak/Classification.lean#L14-L19) combines divergence and the positive-arity symbol without any assumption about its body. Unary and mixed arities are included. [Ground](../weak/Ground.lean#L188-L307) uses no repetition before the first split. The finite walk bound is proved, not inferred from testing examples.
- The reader requested explicit scope limits, separate SK and lambda evidence and a ledger update. [C004](../research/claims/C004.md) covers the actual weak SK and SKI datatypes. [C001](../research/claims/C001.md) handles β and βη separately. The classification does not depend on a formal identification of these datatypes with Rules.

An earlier adversarial read of the mixed case checked the guarded overlaps and tried to break code separation using a function that grows on the left. Counting all its arguments would be unsafe. The actual [separation proof](../weak/Shield.lean#L74-L107) peels the rightmost applications, relying on their persistence and on darkness being invariant. The first read left the all-terminating case unresolved. [C013](../research/claims/C013.md) closes it.

## Verification by the integrator

A [fresh public checkout](../results/classification.log) of the proof revision ran `./weak/verify.sh` using Lean 4.36.0 with warnings fatal. The 6, 36 and 79 root inventories have respectively 158, 188 and 188 WeakCL names. Lean's kernel accepted the final export and Nanoda checked 3556 declarations. [Per-root axiom audit](../weak/class-axioms.txt) for the 43 additions gives 3 without axioms, 6 with propext only, 4 with propext and Quot.sound, and 30 also using Classical.choice. The Boolean test itself is executable. No complexity claim follows from the classical correctness proof.

To inspect just the four main roots, in weak/ after the run, use

```sh
export LEAN_PATH="$PWD/build:$PWD/source/.lake/build/lib/lean"
leanexport Classification -- Presentation.classify Presentation.proper_iff Presentation.singleSource Presentation.decideUniform_iff > build/decision.ndjson
```

Reading this export with the name decoder in [dependencies.py](../weak/dependencies.py) gave 120 WeakCL names. It includes Presentation.simulate, HeadBound's divergence result, the mixed obstruction, both ground directions, Shield.markerBound and Trace.detour. It does not use Peng's negative or finite-control theorem, the earlier sufficient obstruction Presentation.noUniversal, RankProof.noSK or the Interval theorems. The public example returned true and false as expected. The results use Peng's infrastructure and projection ideas. This is not an independent discovery of the answer to TLCA 10.
