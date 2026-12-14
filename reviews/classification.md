# Review of the finite-system classification

13 December 2026. Internal AI reviews for [C010](../research/claims/C010.md), [C011](../research/claims/C011.md), [C012](../research/claims/C012.md) and [C013](../research/claims/C013.md). The formal reader and the two paper readers started separately, without the working conversation. The formal reader did not rely on the paper. The paper readers did not open Lean. The integrator ran the checks.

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

The integrator also ran a separate Lean 4.36.0 check on the clean build, renaming the successful chain to 2 → 1 → 0 → 2 2. The three walk results for starts 0, 1, 2 were none, none and some [2, 1, 0]. Changing the final right child to 0 or 1 made the test false. With 0 → 0 0 and 1 → 1 the fork alone is insufficient because it misses a symbol. The result was false. These checks exercise the nonzero start and coverage conditions. The universal decision theorem is independent of these tests.

## Adversarial paper read

The first independent paper reader rejected the [six-page version](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/2ed137d79b3943901612868d0f13a3693996f9e4/classification/README.md) as an incomplete proof. The reader accepted the rough idea of the ground case and requested a theorem covering observation at an arbitrary fixed address. The [seven-page revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/3d710f4f03c54ef5278bc47d730229e0bc4ee25d/classification/README.md) separates the visit bound, lift and visibility lemma. The challenges and responses follow.

1. **Substitution can destroy idleness.** True. For example x y is idle with x a variable but substituting I makes a redex. The argument substitutes a symbol into the original presentation paths before translating them. No assertion of idleness has yet been made. Every filled subpattern is now itself a closed original tree. Apply the all-terminating hypothesis separately to each one. The formal statements are [closedUniform](../weak/Closing.lean) and [finite](../weak/HeadBound.lean#L114-L154).
2. **K Ω can be idle with a divergent child.** True. A terminating parent does not imply terminating children. A candidate for the next level is used only if it reaches a translated instance of a closed subpattern. That instance independently reaches idle under the assumed hypothesis. The projection proof then bounds the finite head run of the candidate.
3. **K □ never looks at its argument.** A hit at the root is unnecessary. The initial deletion hit is at the bare marker. Its lift gives rank membership on the argument, hence a pending slot at zero on K Mᵢ. This is a focus even if the head stays idle forever. The [visibility lemma](../weak/Shield.lean#L117-L156) uses induction on the context, changing the rank and exit but keeping them independent of i. The [pending argument case](../weak/Visits.lean#L166-L197) uses one literal slot until consumption. An index that is never hit cannot be copied out of that slot.
4. **Joins need not give identical words.** The reader gave I a → a. Only words filtered above a budget threshold must agree. A skipped head step at this budget consumes small arguments and cannot carry a high label. The proof constructs a strictly increasing time map by [alignment](../weak/Align.lean#L125-L161) and [iteration](../weak/Visits.lean#L105-L140). It uses a fixed reference endpoint to bound the first positive label in other diagrams.
5. **The enlarged relation could identify codes.** The [guard](../weak/Opaque.lean#L110-L228) uses only ordinary reduction. A deletion changes one block to another satisfying the same two tests. The [move square](../weak/Prune.lean#L52-L160) uses stability before deriving confluence for the larger relation. Final applications in the codes survive even this relation by [stableSplit](../weak/Shield.lean#L18-L44).
6. **Monotone cutoffs and one budget for all intermediates.** Neither is needed. In [liftedStable](../weak/Visits.lean#L342-L357) the maximum of two budgets is one of them. Both respective cutoffs are met. The lift takes an empty path from a fixed pool member E to E. Only the exit E must be in the chosen pool. The terms Yᵢ may be arbitrarily large.
7. **Scope.** The revision spells out the bare-hole strengthening, nontrivial witness and empty exception. It classifies the stated rule systems. The historical lambda questions have separate proofs.

The draft's compressed explanation needed improvement. None of these tests requires a change to the checked Lean proof.

## Follow-up on the order of quantifiers

On re-reading the seven-page text the first reader accepted the substitution, K T, K Mᵢ, pool, scope and empty-case explanations. The reader initially identified the earlier draft by hash, but described and quoted the seven-page text. The remaining challenge was whether the threshold H of a path X ↠ V could exceed its chosen index i. This can happen. It does not invalidate the bound.

Assuming infinitely many visit indices gives an unbounded word at X before choosing any particular diagram. After choosing a diagram for i, take **any** position above its own threshold H. The high bijection then gives a positive label at V. Its index need have no relation to i. The first positive position at V must hit i by immediate observation or persistence. Its label is therefore at least i+1 and Section 5 bounds this first label uniformly. [retained and visitBound](../weak/Visits.lean#L281-L314) explicitly use this order. The reader accepted the answer without requiring uniform thresholds. The [clarified text](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/16e5f202ef1123417d9c94ed1874ad08d08a7367/classification/README.md) also makes F and k fixed, states the two rank conditions, gives the precise aligned-state invariant and names the step dropping the sibling.

## Second independent paper reconstruction

A second reader started from the original statement and the seven-page paper without any Lean files, previous reviews or prior working conversation. The reader agreed with the marker construction, lifting and repeated-hole argument. The reader requested explicit induction in the finite projection, both inequalities in high matching and a worked overlap. The concern over the threshold was addressed by the argument above.

The concrete test used U dark, h non-dark, p = (U h U) U and x = K p U. Here p has two dark trailing arguments over U h, so Q₂(p) and Q₂(x). The reader initially took this as a counterexample to excluding a common root. In fact the deletion at x U and the ordinary step at x occur at **different positions**. They join by

    x U → x → p     and     x U → p U → p.

At the very same position an ordinary contraction requires an idle function while a deletion requires a dark one. The reader accepted the distinction and the square in follow-up and reported no remaining mathematical failure with the clarifications. The [release version](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/135986093861c895043ed23799968590f50ca4c3/classification/README.md) shows that example, explains how to keep a finite set covering all required instances at each address, and spells out why a high source label is neither skipped nor decreased. The integrator checked the edits against [the head projection](../weak/HeadBound.lean), [the move square](../weak/Prune.lean#L110-L159), [alignment](../weak/Visits.lean#L105-L122) and [context lift](../weak/Shield.lean#L117-L156).

These are internal mathematical and formal reviews. They do not constitute external peer review or establish priority. The proof, axioms, executable decision procedure and verifier inputs are unchanged since 4166a90. No unresolved objection to the stated deterministic theorem remains.
