# Review of the exact degree claims

13 December 2026. Codex produced the construction, formalization and paper for this repository. Three other Codex readers worked independently in fresh contexts. These are AI reviews. No human peer review or priority determination is claimed.

## Evidence and scope

The first two readers used [Statman, TLCA 10](https://tlca.di.unito.it/opltlca/problem10.pdf) and the [first paper reading](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/ae123716a0879059e8749413c0fe75642c95c16c/degree/README.md). The comparison with Lean used [dc9e658](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/tree/dc9e658bc808f031684116cd32634df520e9e161/weak) and the added [short-input lemma](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/add01be11bf9a16ac936bd10f48a8f42765f0485/weak/DegreeBound.lean). The original problem is unchanged. The [new paper](../degree/degree.pdf) studies existential generation as a property of finite competing-rule tables.

## Early objections and tests

- A proposed reduction from cofiniteness left the auxiliary states uncontrolled. A legal source can begin at a post-check state. We did not use this proposal.
- An early reader warned that forged continuations can discard a payment counter. This is correct. At a pop instruction an arbitrary active stack can be five nested Top constructors over U, deleting all five arguments. Page 3 now spells this out. Only guards from A w N invoke the machine estimate. Cost.step uses affineness for all other machine states. An outside contraction can delete a discounted subtree but cannot take it apart as a proper function prefix.
- The same reader objected that H^i U has a single leaf in unary ranked syntax. Here application is binary and H itself is always a leaf. [wrapLight](../weak/RowGuard.lean#L50-L55) gives exactly i additional non-B leaves. The paper specifies the underlying tree.
- The two-state [countdown](../weak/RowChecks.lean) realizes i pulses on input i and cannot produce more. Both existence tests fail despite arbitrarily large finite runs across inputs. The perpetual and silent one-state programs test both answers.

## First paper reconstruction

The first reader opened Statman's statement first and reconstructed the upper bounds, postorder printer, extra final pulse, fixed input and all-B obstruction without Lean. The reader rated the first draft plausible and **insufficient as a self-contained proof**. They requested a full induction on costs, protection through interrupted instructions, a fixed-controller compilation, an explicit explanation of arity, and clearer hole counts and attribution.

The [appendix](../degree/details.pdf) gives the three cases of the instruction induction, the cost derivation and preservation for every kind of step, and the fixed tape-to-stack compilation. Arity is a condition on redexes. Even D with declared arity one admits two arguments because application is unrestricted. The theorem separates a witness-chosen positive count from each prescribed h ≥ 1. Peng’s Theorem 1.3 was checked on page 2 of the hashed original.

One proposed shortcut from the review is incorrect. We cannot turn a repeated-hole witness into a single-hole witness by freezing the other occurrences. Its promise concerns identical fillings only. [C018](../research/claims/C018.md) gives a counterexample. The proof uses an all-B target in all holes together. The same reader accepted the size corollary for total computable bounds on a measure dominating the fixed non-B count.

## Second paper reading

A fresh reader of [eecc322](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/eecc3222d2b802ffad684254d139df94c6afa216/degree/README.md) confirmed the hostile example and the local size obstruction. They wanted the supplied pair and copying step specified and the two-stack construction justified independently. The revision uses E V U and D U □ on odd pad lengths and describes exactly h independent copies. The appendix spells out the controller, the role of the ignored second input and its compilation. We agree with both readers on the historical scope. These are extensions to finite competing rules.

## Follow-up after the requested repairs

The first reader returned to the [expanded argument](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/c9932f04a4ae92ea3840c1ebec95ba51c4ac7707/degree/details.md) without opening Lean. They found the multiplicities, guard and cost inductions and size consequence satisfactory. They still described the two-stack compilation as schematic and requested a standard lemma or explicit construction. We supplied [transition templates](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/01ffc284ea31ea9f141210b7bfbfd236555f08eb/degree/details.md#finite-compiler-lemma) including label allocation, raw input reversal, block packing, all three head moves, blank underflow, and the location of the pulse instruction. The root versus internal step distinction and the three pop continuations are now explicit. The input to the compiler lemma is a finite tape table. As usual the fixed matrix deciders exist by computability. There is no transition list for a particular universal decider in the repository.

The second paper reader then checked those exact templates in [01ffc28](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/01ffc284ea31ea9f141210b7bfbfd236555f08eb/degree/details.md). They confirmed orientation through Reverse and Pack, blank underflow at a block boundary, exclusion of partial blocks, the order of the left move, even and odd inputs, and the prescribed pair. This resolves their earlier reduction objection. Their remaining qualification is the scope of the finite-system variant, recorded above.

As a separate regression test run `python3.12 degree/check_transitions.py`. The [script](../degree/check_transitions.py) compared a direct tape operation with the displayed macros for all 40 words of length at most three on each side over an alphabet of three symbols. For each pair it covered three cyclic choices of the written symbol, three directions and both pulse flags. All 28,800 single transitions and 81 headers with lengths 0 through 8 passed. Removing the restoring swap in Other in a scratch copy made the test fail at its 600-instruction limit. That limit applies only to test fragments. No general statement is inferred from finite tests.

## Separate Lean comparison

The formal reader checked the original PDF hash and distinguished its nontrivial context from the two explicit multiplicity conventions here. The source question does not separately prescribe closure of X or multiplicity. The new applicative syntax has no binders. The reader found no mismatch in direction, closure, fixed witnesses, substitution order, pulse counts or hole counts. In particular a run is finite, productivity quantifies over arbitrarily large finite counts, and the negative result includes open sources. The reader checked Signal.shortInput and accepted the C024 deduction conditional on the ordinary hardness proof.

The reader specifically objected to treating the degree claims or fixed-controller construction as formal theorems. The paper and entry points therefore distinguish the Lean equivalence for arbitrary programs from the ordinary proof of effective hardness. The three controls do not establish that hardness. RowFixed checks the two header instructions and the one changing row, without implementing a universal Turing machine or formalizing Post’s theorem. The historical result for the standard calculi remains Peng’s.

## Cross-checks of the paper

The final proof uses the same two searches with disjoint control states. On even pad length 2e search for witnesses at row i. On odd length 2e+1 ignore i and search the supplied-pair predicate. After preprocessing the controller has no transition back to either header state. Every successful search ends with one pulse. At the first unsatisfied requirement it searches forever without pulsing again. This verifies the order of quantifiers and the computable one-row change. No controller has to recognize which rows are productive.

For the pop example each contraction of Top x y returns x. Iterating this five times on the active stack absorbs the empty, zero, one, other-stack and counter arguments in order. This example is outside the protected execution lemma. In the positive example two symbols and one Join require three tokens, then one extra pulse returns U. Repeated copies contract independently because all positions are available.

The older [choice paper](../choice/choice.pdf) now points to the degree proof. Its first three pages render identically to [the previous PDF](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/1c574ab7397f4799c405bc2d4fecb8b8e90e5d05/choice/choice.pdf) at the inspection resolution. Page 4 changed only at the former open-bound sentence. All four pages still match the Markdown, all 24 destinations were checked, and the new PDF reproduced at SHA-256 a810b769772493cfb1cdb1b6bb5e30b3e9eb3e7d631b22d4c1387935f63d9f4b. Older checksums in A019 refer to the earlier versions.

## Integration and checks

The original TLCA and Peng PDFs and upstream revision matched the [source log](../sources/README.md). The latest [claim](../research/claims/C023.md) covers one fixed hole, repeated copies of the same target and exact counts. A one-hole printer is already a closed proper witness. The forward proof builds an arbitrary tree by choosing a reduction that leaves the target alone. The reverse proof includes open terms and unrestricted interleavings. The no-bound conclusion in [C024](../research/claims/C024.md) applies to pattern size, even with unrestricted source size.

A [fresh public checkout](../results/degree.log) of [add01be](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/add01be11bf9a16ac936bd10f48a8f42765f0485) ran `./weak/verify.sh`. Lean 4.36.0 compiled with warnings as errors. The exact [individual reports](../weak/degree-axioms.txt) and isolated inventory passed for 47 new roots. Only WeakCL.Star, its constructors, recursor, map, single and trans occur under WeakCL. The combined audit passed for 189 roots and 191 WeakCL names. The axiom set is propext, Classical.choice and Quot.sound. Lean's default kernel accepted the export and nanoda checked 4,360 declarations. The proof and verifier sources for this run remain unchanged in the documentation update.

The [rendering record](../research/approaches/A026.md) describes page, text, link and byte checks. These checks and repository regression tests are separate from the mathematical review. The classification makes no claim about the smallest possible alphabet or the exact degree of the earlier four-symbol family.
