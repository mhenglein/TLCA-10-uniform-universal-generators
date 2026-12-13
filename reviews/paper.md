# Reading the rank proof

13 December 2026. These are AI-assisted checks, separate from external peer review.

## Comparison with Lean

The reader who had examined the formal proof compared the revised argument to the original quantifiers. The earlier final-slot convention is gone. Stopped states repeat and pending arguments are handled by a separate finiteness argument. J corresponds to Visit, G to Lifted and the application cases to observe. The order proof uses the same embedding on the high subsequence. The reader found no substantive mismatch and asked for two clarifications. Section 4 now spells out the exclusion of every budget from n onwards and limits the theorem to the two signatures. The extra repeated-hole observation is a paper corollary. The checked one-hole statement suffices for it.

## Production checks

The integrator inspected all four pages rendered with Poppler. Extracted text on each page matched its Markdown after removing formatting and normalizing whitespace. The PDF contains twelve link annotations. The original TLCA statement and the preprint were fetched, and every linked Lean path was checked at the pinned proof commit. See the [build instructions and length comparison](../research/approaches/A005.md).

## A skeptical reconstruction

A fresh reader used Statman's PDF and the paper without opening the Lean sources. They reconstructed the chain from the normal payloads to the context induction but judged the first draft a sketch. We retained the objections and checked each against the proof.

- The reader asked whether protection follows from pullback. It does not. It is a separate rank requirement. Section 1 now distinguishes it from the bound for small terms. Section 2 proves it for the normal-form tests by confluence. Section 4 proves it for the lifted tests by pushing one move along both segments.
- The reader questioned order and multiplicity. The fixed reference path supplies one threshold and the budget supplies another. Their maximum works for all endpoints. On the actual path the very same embedding restricts to a bijection above its own higher threshold. In increasing order, the j-th position must map to the j-th position, independently of label repetitions. An arbitrary increasing injection would not suffice.
- The reader requested more detail on disjoint contractions, copying, erasure, identity and waiting arguments. Section 2 now tracks marks for each rule explicitly. A duplicated argument has two positions. No choice of a preferred copy is required. The pending slot in Section 3 stays literal until consumed, even if the run never terminates.
- The reader alleged that t must be monotone. The two-case proof in Section 4 disposes of this objection. If b ≥ c we have t(max(b,c)) = t(b), and otherwise it is t(c). Both inequalities are hypotheses. No change to the mathematical construction was needed.
- The reader asked for the exact grammar, closure convention and the two context cases. The paper states all three constructors, permits open sources and contexts, and uses closed SK markers. I is present throughout the proof of the larger system. Only the final restriction to SK uses inclusion.

The [formal review](lift.md) independently checked the relevant Lean steps.

## Follow-up reading

The first reader withdrew the cutoff objection. They continued to regard the intermediate draft as an outline, especially the lift and the argument which can wait forever. The [revision](../negative/ranks.pdf) now gives the explicit induction on lifts and the threshold max(t(c), L). [liftedStable](../weak/Lift.lean#L34-L52) requires protection only for the input rank. The output protection bound is independent of the witness budget. The first rank is invariant by confluence.

The reader also asked whether S could create a second waiting slot. On the unique head run of X, duplicating the designated argument requires consuming it, hence a hit. Before that, it remains at the same distance from the right. This is exactly the permanent case in [manyHits](../weak/Detour.lean#L76-L91), using [Pending.fixed](https://github.com/Galuisss/double-fixed-points-and-uniform-universal-generators/blob/075d307f1acc50eb6585c66221867a56ddab7cd6/WeakCL/Occurrences.lean#L75-L92). The paper now defines the suffix count as input length minus arity, takes the maximum over the finite pool explicitly and identifies the rank and position in both context cases. These are the integrator's responses. The skeptical reader did not certify the final text.

A second fresh reader accepted the interpretation and challenged the passage from high labels to a uniform first-label bound. They requested an explicit position lemma. The [final version](../negative/ranks.pdf) gives the lemma, indexes both sets of positions, and calculates the bound using p(t) ≤ x(0). The reviewer did not read Lean. The corresponding checks are [alignAll and projection](../weak/Project.lean), [Match.fixed and rigid](../trace/Rigidity.lean#L71-L115) and [firstBound and detour](../trace/Rigidity.lean#L130-L199). The same time map gives the inequality and the exact bijection on large labels, so no ambiguity between repeated labels remains. This is the integrator's assessment after the revision. Neither fresh reading constitutes independent approval of the final wording.
