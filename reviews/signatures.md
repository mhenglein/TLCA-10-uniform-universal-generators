# Review of finite recursive presentations

13 December 2026. A separate read-only Codex reviewer checked the [rules and simulation](../weak/Compiler.lean), [transfer](../weak/Signatures.lean), [examples](../weak/Examples.lean) and [slot theorem](../weak/BoundsExt.lean) through b20368f. The integrator checked that these sources are identical at dffc702. This was an internal review.

## Mathematical checks

- **Grammar.** One unconditional rule per symbol at a fixed arity, including zero. No inert primitives without a rule, overlapping alternatives, matching on contents or binders. Slot zero denotes the last parameter. The self-application vector uses that same order.
- **Direction.** A rule application translates to a forward path instantiating a finite template. Compatibility gives both application positions. No general converse or reflection of conversion is needed.
- **Separation.** A K realizer works on all open arguments. The proof uses variables 0 and 1, so restricting this law to closed arguments would leave a gap. The other route compares outer tags before the second argument arrives. It needs both an erasure witness and an arity of at least two.
- **Erasure.** Omits checks syntactic absence only. The broader withBinary theorem accepts semantic erasure whenever the specified fixed trailing arguments and common reduct are supplied. There is no decision procedure for finding them here.
- **Holes.** Pattern.one selects the same position for every target. The other copies reduce to the fixed translated exit, leaving a one-hole context. tailSlot locates the translated argument with the prescribed number of remaining arguments. Source, admissibility and exit have the directions required by slotBound.

The ternary projection, the mutual system without K and the positive nullary system match their stated claims. No mathematical objection remains. The nullary example excludes a universal negative result for the unrestricted grammar.

## Verification objection and resolution

At b20368f the standalone checker still covered just the rank proof. The reviewer flagged this gap. The [updated verifier](../weak/verify.sh) at dffc702 includes Compiler, Signatures, Examples and Audit. A [clean clone](../results/extension.log) passed both kernels for 36 named roots, including all 14 selected presentation theorems and examples. The reviewer relied on static inspection. The integrator ran the checks.
