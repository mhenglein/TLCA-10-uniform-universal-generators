# Evidence for the restricted switches on 14 December 2026

[Issue 104](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/104) · Base af08a34a2eb6ed0832f3c367c46f70b5b1f9fad5. Independent readings here are by separate Codex agents. No human referee or publication review is claimed.

## Candidate testing

Two readers independently checked [C104](../research/claims/C104.md) in the initial version using positions along a head computation. Both verified the bracket paths, the effect of unchosen and independently chosen copies, containment of hidden terms, the case of the first search failing, all positive counts and the fixed order of quantifiers. One reader objected that the short explanation of head standardization did not itself prove termination after duplication. The revised proof works directly with all reducts. It needs no head standardization. It changes the final normal atom in the tests from I to S to match the upstream payload.

The second reader checked that revision and [RightSlot](../weak/RightSlot.lean) against the definitions of payload, Pending, Dev.strip, Shield.Dark and Dark.split. Pending counts the operands strictly to the right, so the argument of interest has index 1. The reader confirmed the common cutoff for all positions, the assumption of a path to a dark prefix with trailing F I I and the use of the exact projected endpoint. The proof of the classification is ordinary mathematics. The upper bound and the search machine are inherited from C023 and the construction in §§4 and 20 of the switch paper. The negative result does not assert finiteness of arbitrary outputs from a rejected source.

The enclosing K (K Ω) is important. The shorter prefix K Ω can itself be hidden. The literal Z at the end of Dq ensures the displayed operand cannot disappear into a closed ordinary branch even on an ordinary target. All data copies may reduce independently.

Run the following in the dedicated checkout, with Lean 4.36.0 on PATH.

```sh
./weak/verify-right-slot.sh
```

[Focused output](../results/right-slot.log). The script pins Peng's upstream revision 075d307f1acc50eb6585c66221867a56ddab7cd6 and builds the local dependencies with one Lean thread. The two declarations use only propext, Classical.choice and Quot.sound. This is a focused Lean elaboration and axiom inventory. It leaves the existing four-symbol export and dual-kernel audit unchanged. The machine-to-source reduction, data enumeration, endpoint projection and hierarchy conclusion have not been formalized as a single theorem.

## Previous work

Rechecked [Statman's question](https://tlca.di.unito.it/opltlca/problem10.pdf), the [RTA version](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/54.html), [Peng's preprint listing](https://hexagonmath.org/search?per_page=100&subject=cs.LO) and the pinned [formal development](https://github.com/Galuisss/double-fixed-points-and-uniform-universal-generators/blob/075d307f1acc50eb6585c66221867a56ddab7cd6/WeakCL/Development.lean). Direct web access to Peng's PDF failed on this check. See the [source record](../sources/README.md) for its earlier verification. Peng settled the historical problem. C023 and C034 let other rows vary. C032 supplies the particular switch here. A limited web search for uniform generators, weak SKI, Statman, Peng, candidate testing and arithmetical complexity did not locate this fixed-program statement. No priority inference follows.

## Last fresh answers

Three readers examined the [complete proof](../notes/2026-12-14-gates-fresh.md) for [issue 105](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/105), including two who did not devise the comparison calculus. All passed the ordinary obstruction within its stated hypotheses. The proof uses §§33 and 38–40 of the main edition. It does not use a proof from either paused branch.

* The first independent review checked lower comparisons and reversals, canonical inputs, legal residuals, the finite pool and the bound for the new atoms of an unbounded answer. The measurement was clarified to end at the pre-contraction state of the first high step.
* The second independent review checked silent leaves, the root contraction, rebasing, the source of each mark, selection and the marker. It caught an incomplete description of the final separating argument. Use K raised m−n times around K at position n+1 throughout when distinguishing n < m. This absorbs all trailing arguments.
* The third reader helped develop canonical inputs and independently checked the written argument for circularity. The exit for the completed answer is needed separately, before the prefix estimate. Rebasing enlarges the permitted frame vertices only, keeping the actual initial switch and competitor thresholds. This is now explicit.

The criterion and computability deductions use the finite positive read in C098, C029 and the machine lower bound. The read needs no proof that the whole tree is finite. The promise still constrains negative instances. The level comparison, assignment of codes to shapes and choice of representatives are mathematical devices. They provide no algorithm for recognizing a strict tree.

## Agreement on fresh arguments

Two readers independently passed the [proof for issue 106](../notes/2026-12-14-gates-agreement.md) as ordinary mathematics. One checked marks below the root of the changed branch, head factorization with independent choices, early completion and all three premature literal heads. The other checked the disjoint square with restrictions and C067, the source estimates at intermediate instructions and the suffix at a terminal split. The wording now specifies the new mark position, freshness and the two operands of the marker. The second reader supplied the counterexample in [C106](../research/claims/C106.md) to a weakening from whole terms to variable responses. The activation Z I U was checked against C057. The degree of disagreement follows separately from confluence and C030. The new proof does not use an asserted common normal form, a uniform bound on the lengths of head runs or C105.

## Bounded controls

One additional reader replayed [E104](../experiments/records/E104.md), verified all six original file hashes and independently counted the 794 genuine duplications of a single label. The third agreement control had used two identical implementations of K I. It now uses two distinct programs and checks this distinction before reduction. The record now separates repeated identities, genuine duplicates, and literal calls to the chosen gate. The compact evaluator uses root matching on interned nodes. The unit tests independently check it against tuple contraction and direct substitution. These are finite path checks only.

The review of the more general comparison found a wording issue also relevant to the proof for C105. A single reversal inserts charges strictly below the budget p. Later aligned events can raise them to p. Both arguments use the cutoff strictly above p. The proof of C105 now specifies this bound on compositions. No numerical estimate or conclusion changed.

## Arbitrary programs opposite a fixed eraser

Two readers independent of the construction examined the entire [proof for issue 107](../notes/2026-12-14-gates-closures.md). A third who helped devise the comparison also checked the full written argument. No pre-existing draft on earlier-input cycles is a dependency. These were ordinary mathematical readings, without formal proof checking.

Both independent readers identified the same incorrect strict inequality in the original draft. At budget 2 one may reverse ordinary steps from K to I K and then to I (I K). Each insertion originally consumes an argument of cost 1. The resulting first step consumes I K, of cost 2. A single reversal inserts charges below p, while a composite can insert charges up to and including p. Both reviewers judged the theorem valid with this correction. The proof now states the weak inequality for composites, uses only positions strictly above the cutoff and transfers intermediate state measurements one operation at a time. The parallel statement in C105 was clarified too.

* The readers checked that whole-call abbreviation cannot discard a path to a different disjoint label. The interior of an abbreviated call cannot acquire the other label on a head run. Only its trailing operands can lead to it. Selection still works on the abbreviated template.
* They checked literal prefix identity under packing, including an already active public value, the budget of each extra prefix on reversal and the unchanged history of every residual pack. The private phase precedes all public values. At paired ordinary heads the literal letters agree. The lower cost requirement at stage zero persists at every positive level.
* At an enlarged mark the root step uses the old function witness and new operand witnesses. A variable head is removed by descent through strict subtemplates. In the exit induction the ordinary mark sources through level j−2 suffice for their exits through j−1. Public exits below j precede the selections that recover their sources. A private argument discarded above a marked K in function position does not invalidate a public witness. One level per application descent suffices.
* The criterion uses C029 after abstraction in the exposed variable. Compare the lower bound in C105 and the one-input example in C054. Ordinary conversion by C106 covers both Boolean wrappers. No necessity of erasure for arbitrary competitors is claimed.

For the finite controls and their limits see [E104](../experiments/records/E104.md). The raw selection and packing checks are finite examples. No Lean theorem is claimed for the closure construction or its hierarchy consequences.

## Extensional agreement

Three separate readers checked [C108](../research/claims/C108.md) and the [ordinary proof](../notes/2026-12-14-gates-extensional.md). Two independently found the example with D D and G G refuting transitivity of the earlier literal-head test. The repair allows a separate witness for the function of an application, even after saturation. The written proof uses the beta factorization and eta postponement references in §1. All three readers passed that reduction, including a head run ending partway through a primitive.

Two readers asked for a uniformity clarification in §3. For a structural application still containing a forbidden name, induction is now on the size bound of the exit, since both child endpoints are strictly smaller. An application that loses the forbidden names instead uses the lower-rank ordinary assertion for the whole term. No inference from an arbitrary bounded application to bounded exits of both operands is made. The readers checked zero-step weights, suffix removal, prior substitutions, the K and I boundary cases and uniformity of the source bound along a whole head segment. This is an obstruction only.

## Replay and relation to the final classification

At `388b79ddc7cb988ad5b3d44c1c12816d7c1307d9` the clean `scripts/reproduce.py` run passed 38 tests and all 15 registered experiments with Python 3.12.4. A clean focused build of `./weak/verify-right-slot.sh` and `leanchecker RightSlot` passed with Lean 4.36.0. At `dae086e0f4e03ffe9a9e52bcd7c7755e4c78b772` the [combined replay](gates109.md) passed 41 tests and 16 experiments. The new focused export also includes both RightSlot roots in the two-kernel check. It does not formalize the rest of C104 or the ordinary arguments C105–C108.

The later direct retrieval of Peng's preprint succeeded and matched the [source record](../sources/README.md). [C109](../research/claims/C109.md) now gives the exact degrees. It uses neither C104's special M nor the extra assumptions of the earlier upper-bound investigations.
