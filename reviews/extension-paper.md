# Review of Finite factors in weak reduction

13 December 2026. Internal review of the companion to [the rank note](../negative/ranks.pdf).

## Comparison with the formal statements

The integrator checked the order of quantifiers in [finiteFactors](../weak/Factors.lean#L168-L177). The witness list precedes the choice of reduction flag and both factors. The exit is local. Conversion means a common SKI reduct. The [controlled-family comparison](../weak/Controlled.lean#L117-L148) uses a fixed list and depth bound and explicitly adds K to the list for the marker example.

The [pattern definition](../weak/Signatures.lean#L90-L108) requires at least one hole and a common target. The compiler uses the same vector order at the definition and use of each head, with the last argument at index zero. The theorem assumes the K law on open terms, whereas the eraser in the other route only needs closed inputs. See the independent static reviews of [factors](factors.md), [the counterexample](boundary.md) and [the simulation](signatures.md).

## Fresh reading and revisions

The first independent Codex reader started with [Statman's original question](https://tlca.di.unito.it/opltlca/problem10.pdf), then read only the two papers. That reader regarded the conclusions as plausible and the local counterexample as sound but considered the explanations incomplete. The [first public draft](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/effa1c6ec5601985f6b4eb4c00d461efafbdf8b0/extensions/README.md) remains available. The [revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/0f69abe3c0905c6ee971d516a27c557b77ff4ffe) addresses the eight points below.

1. Define O(k,y). The slot proof now inducts on depth for an arbitrary rank, then applies the failure rank to the observed argument. Each sibling has its own exit at the same budget.
2. Induct on the number k of removed arguments for a single step. Inside the function child, observations at k−1 are included in those at k. At an S contraction the argument classes give an explicit representative for every possible prefix.
3. State the fixed slot corollary for f t q₁ … qₖ, which directly applies to the translated eraser.
4. Restrict head preservation to F/G. The ternary projection does expose an argument.
5. Define the tag as the final argument of an unsaturated S. Weak reductions of the one-argument form preserve a tag of the form K a up to reduction within a.
6. Prove separation by reducing a join of two successors to a join of their predecessors. For the projection case, the paper follows the formal proof's two-variable test instead of the longer variable sequence suggested by the reader.
7. Require every trailing argument to be closed. This was explicit in Erases from the start.
8. State the one-step simulation and give its rule, nullary, unary and application cases. The wrapper applies only from arity two upwards.

## Publication checks

- The five rendered pages at 0f69abe were read as images. After removing markup and whitespace, every Markdown page matched the text extracted from the corresponding PDF page. There are 20 distinct link targets. Each GitHub file matched its pinned tree entry and each line interval was in range.
- The two external links are the original TLCA statement and Peng's preprint. The preprint was fetched directly again and matched the [recorded SHA-256](../sources/README.md). The original rank paper reproduced byte for byte with the shared renderer.
- The paper and proof use different conventions for the direction of enumeration of simultaneous arguments. Both supply each abstraction with its own argument in the same order as its definition. The comparison uses the code vector only as a fixed ordered finite list.

## Re-reading

The original reader reconstructed the revised proof at 0f69abe without opening Lean and reported all eight objections resolved. Two suggestions for further explanation concerned the join orientation and the subtrees of a cheap path.

In each diagram u belongs to D(b). Only the double arrow is budget restricted.

    Source     t ⇒ v ↞ u
    Exit       t ↠ v ⇐ u

A pool member starts with all its subtrees in that pool by construction. During a cheap move, an unchanged subtree keeps its representative. A rebuilt node above a contraction stays convertible to the old node. K and I return an existing subtree. S a b c → a c (b c) retains the root class. Its two new children have representatives in D(b+1), since each of a, b and c is a reduct of an element of D(b). All their proper subtrees were present before the move. Disjoint moves preserve the same bound, so induction along the path never requires D(b+2). This is [moveGood and routeGood](../weak/Factors.lean#L50-L69).

## Second reading

A second paper-only reviewer found no counterexample to Theorem 1 but considered 0f69abe insufficiently explicit to reconstruct independently. [The revision at 98250e4](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/98250e4c99449d989007400102143d2eaeec2518) makes the following changes.

- Identify both arrow directions explicitly and give the strict bound from the finite pool and the protection threshold. The recursive bound B now takes the maximum over depth zero and the two possible innermost layers. It is an existence proof. In particular the cutoffs from the rank note are not supplied by an algorithm.
- Include the cheap-path subtree induction in the paper. The no-crossing case uses that induction and the remaining case uses the slot bound.
- Specify the outermost code-vector abstraction. For an omitted parameter, fold the preceding fixed arguments into f and use the remaining ones as the closed suffix.

One proposed correction to the projection calculation was mistaken. The reader expected T(tᵢ) after supplying both x and y. Left associativity gives (T(p) T(tᵢ) x) y. The simulated projection consumes T(tᵢ) and x. The result is T(tᵢ) y. This agrees with [towerSeparated](../weak/Signatures.lean#L203-L226). The revised paper displays both paths so the remaining argument is visible.

All five revised pages passed the same image, text, target and line-range checks. An independent rendering from the updated Markdown produced identical PDF bytes.

The second reader then reported all six objections resolved, including the projection calculation. The rank lift and commutation of cheap moves from the earlier paper remain dependencies. The two fresh readings and the code reviews are internal checks by separate Codex agents. They do not establish priority or external peer review.

## A bound independent of the trailing count, 13 December 2026

A separate Codex reader reviewed [the argument](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/12791d4b8aac3c02a534928866fe7c81bcc9a45f/research/claims/C067.md) and [the paper](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/7f1f00621fb44e95b5b452baf47a1ab8a0a54762/extensions/factors.tex) for #67, then compared the formal work for #68. The main objection was a stronger interpretation. Only the deterministic states have a bound on **all** subterms in the relevant case. At the actual endpoint the argument covers prefixes and direct arguments. A subterm inside an argument can violate the proposed estimate, as in Example 4.1. The reader accepted the bounded case and the use of an unbounded event word to bound the first aligned time, even with a zero first label.

The [revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/a46924d5fec0f3472e409c773820f54a03fded6e) puts the scope warning immediately after Theorem 3.2, quantifies the common exit budget explicitly in Corollary 3.5 and distinguishes the rebuilt prefixes from subterms inside their new arguments. The former have representatives by conversion. The latter lie in the pool by subtree closure. The reader also asked about a possible indexing difference, resolved in the [formal readback](factors.md). The reader checked the changes and reported no remaining objection. The result concerns ordinary applicative SKI only. This internal review does not establish novelty.
