# Independent checks of the competing-rule extension

13 December 2026. The readers were separate Codex agents given fresh contexts and read-only assignments. These are internal independent reconstructions, without external peer review.

## Formal reading

The formal reader checked Statman's question and RTA 54 against the [four-symbol worktree](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/tree/68407f89c67c668487ae46591831eed6bcb85e35/weak), the [ground proofs](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/tree/7e609214469df392f5ba59d3f80343b212f20ff1/weak) and [executable](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/tree/8c496283e82198377fe026091ae6f8d8de523cee/choice). The reader found no direction, closure, multiplicity or unary-use error. The source term and the entire context precede the target quantifier. Individual paths choose freely. The negative proof allows open terms.

The reader raised three substantive release conditions.

1. **Machine scope.** No deciding program in this particular two-stack model is the direct kernel result. The initial claim record referred to an ordinary bridge that was still missing. Section 3 now gives a concrete input encoding, prefix construction of both rule bodies, stack initialization, tape simulation and the literal reduction sequence for each instruction. Only terminating runs are compiled forward in the proof.
2. **Reproduction.** The standalone topic branches lacked the combined verifier and some linked records. The [integrated proof](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/65e29fc2aa07df7107e586f70ee3986e74c6b53b) checks the exact new inventory as well as the three earlier ones. See [clean log](../results/choice.log).
3. **Proper context.** The general Lean equivalence appends an open sibling. The four-symbol construction gives a closed G and reaches every closed tree. A closed proper witness follows immediately by taking G K and the pattern □ K. K still erases and S still duplicates. The argument-use restriction is only on the two Z rules.

The reader also compared the source descent, profile algebra, action closure and capped counts with the Python implementation. Its five regression groups include real derivations, deterministic comparisons and strict separations. No completeness inference is made from these tests.

## Integrator checks

The [fresh public checkout](../results/choice.log) pins the Lean and upstream revisions. The combined export contains 142 audited theorem roots and 191 WeakCL names. Compared with the deterministic inventory, the extra names are three generated constructor facts. [Exact reports](../weak/choice-axioms.txt) show which roots use each of the three standard axioms. Lean accepted the export and Nanoda checked 3,940 declarations. The proof and verifier inputs are unchanged since that checkout. No archived Lean objects were used to certify this run.

The [test log](../results/ground.log) is separate from the formal proof. Direct reductions to each target of size at most four leaves terminate because no ground step decreases leaf count. Only the tests use that size restriction. The [PDF evidence](../research/approaches/A019.md) covers text, pages, reproducibility and links.

The formal reader subsequently inspected Section 3, the combined proof and the clean run. The reader accepted the encoding, tape and stack order, the diagonal, the argument-use restriction and the closed one-hole example. The remaining editorial requests were to write M = t Q(t) explicitly, say that every painted subtree collapses to the same variable and distinguish the ground identity test on paper from the Lean equivalence for the two pattern predicates. We made all three edits. The general Bare certificate equivalence is itself a [Lean theorem](../weak/MachineChecks.lean#L6-L19).

## Paper first

Two further readers worked from the original TLCA page and the paper without opening Lean or earlier reviews. The first also read RTA 54. The ordinary SKI marker bound was a named input, not re-proved by either reader.

- The first reader reconstructed the selection, diagonal direction, table encoding and two stacks from [2eb93d9](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/2eb93d93dce41f72290e63c59594d1d7aec655a1). The reader asked for an explicit auxiliary nullary relation and path induction. Section 1 defines both rows. Section 2 now translates each unary step by contracting only its left child in the nullary system. The nullary relation also allows choices at a bare Z. We only use inclusion from unary paths to nullary paths. In the yes branch M reduces to Ω, so M and both alternatives are dark. The reader agreed this resolves the direction objection.
- The second reader reconstructed [1a5b3e2](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/1a5b3e26e120552eec6574d2647c9bae44987cc2) and challenged the effect of unbounded copying, purity of the suffix, and the input to the classifier. The [revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/361d7e2cc1306efd66f260326fc4b29110383ea9) states the disjoint-block invariant. By hypothesis every inserted alternative is closed and dark, so each surviving block is also closed and dark. Initially every Z projects to the same fixed fresh variable. When the address enters a block, that suffix of the target is pure. Otherwise at most 2^n subsets of n fixed positions can be final roots, independent of how many transient copies existed. The external computation builds the rule table from a prefix word. It never decodes an SKI value. The reader found no remaining fatal gap given the stated marker and confluence inputs and emphasized the hypotheses and one-way inclusion above.

Both readers distinguished the generalization from Peng's original TLCA result. The proof of the projection is [formalized](../weak/Inert.lean#L72-L211), as are [unary inclusion](../weak/UnaryChoice.lean#L40-L64) and the [ground inductions](../weak/ChoiceGroundAction.lean). These checks do not give a novelty finding.

## Binary count

The first paper reader also reconstructed [the two-symbol case](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/0639d51bbf33f5be0ae771111a479e6de62483ea). The count is 639 direct, 79 Single without Bare, two requiring repetition and 304 failures. In the absence of atomic moves and with all four pairs covered, each tree has a source symbol that can depend on that tree. This does not give a single direct generator. The [note](../choice/binary.pdf) uses that order of quantifiers. The separate [comparison](../results/binary.log) checked all 1,024 normalized tables against saturation.

No mathematical objection remains unresolved within the stated scope. The tape bridge, finite size argument, binary count and the executable itself are outside the Lean kernel. The upper complexity bound for Single and Uniform is not claimed sharp.
