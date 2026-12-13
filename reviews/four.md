# Independent readings of the four-symbol results

13 December 2026. These are separate AI-assisted readings and author responses. No external peer review is claimed.

## Read the question and the papers first

One reader started with [Statman](https://tlca.di.unito.it/opltlca/problem10.pdf) and reconstructed the argument from the [four-symbol draft](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/323e877ef914303deecd0395616a8db0633c52c9/packing/README.md) and [SKI draft](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/0da3ca0016d85014f576c2255d2673cf826215f7/four/README.md) without opening Lean. Existence uses one fixed source and one fixed context. Each target needs a forward path to the exact term. This extends the systems in the question.

1. **Unary choice.** The reader first thought Z consumed the target and suggested Z I. The second path actually runs from Z (K k) t to M (K I) (K k) t and then to K Ω (K k) t and Ω t. Only K k is discarded. The extra I would change that path. [The new display](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/2580367a6a602b918c4bac0aeec3432453354842) makes the application order explicit. The reader withdrew the objection.
2. **Arbitrary histories.** The draft did not give enough detail to reconstruct the printer rules, both instruction libraries, the frozen lookup at an unused label, the treatment of active counter tails, the pop branches and the cost clauses. The [revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/06af43917b35080cfc4a9be7a9f0e343dab9379d) supplies them. Labels cover printer steps inside the tail too. The weight counts the full finite record of each surviving label. Each original tag in the normal form must already have been present at the endpoint.
3. **Reconstruction.** At [27733d1](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/tree/27733d1a56b7ea32445c153bcf0d6adaa49098dc) the same reader accepted both revised arguments, including the estimate and supplied-pair reduction. They suggested improving the separation between the three printer cases and expanding a sample library. The final [paper](../packing/packing.pdf) gives the two libraries and the direction of each case. No mathematical objection remained from this reading.

## Adversarial check

Another reader challenged the cost bound for a forged source and the availability of B from a library. On reading the expanded rows they withdrew the proposed bypass. Each introduced B in a library is sealed inside F = B K. Nothing can open this application. A frame assembled by reductions pays for its own B through its K in the estimate. The other uses of B are the charged pushes. A token applied to the next continuation may be counted as dispatched even if a particular reduction stops before finishing its administrative steps. Section 4 compares two continuations to normal form, including the unused lookup. It never assumes that the given path evaluated in program order.

The earlier token with K I in the first slot produced f w K. The corrected K J discards the last argument. The [checker](../packing/check.py) tests the extra-K mutation, early reduction in a discarded library, the three stack cases and a target containing an active printer. These executions are examples only.

## Compare with the formal semantics

A separate reader checked the [original](https://tlca.di.unito.it/opltlca/problem10.pdf), [RTA 54](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/54.html) and the Lean definitions. They read [time and halting](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/3cf761dcd9b80182e5b41f305e0ebab27d0f7e92), [continuations](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/3fdd726d0a5f6a3fd1bc7a8b118521bba1cd6cdd) and [strict separation](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/371f6450457c9ca37e35e23d9cf126e768a4528f). The strict theorems state Single with failure of Bare. Uniform follows by [single_uniform](../weak/Choice.lean#L54-L58).

At the [combined proof revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/1b1b819fe6b48ccef0c5de73f125b44c51c3f0ce) the reader also checked same-source hole elimination, independent arguments, the mixed projection, the factored makeExit lemma and the two-library selector in Pack. They independently confirmed the unary path. No outstanding discrepancy was reported. The [replay](../results/four.log) is a separate check.

**Limits.** Lean checks the machine equivalences on the restricted SKI families, sufficient tests, separations, the hole equivalence, and the affine compiler operations. It does not check the complete history and cost proof on four arbitrary rows, tape coding or the arithmetical hierarchy. The [SKI working paper](../four/four.pdf) leaves the converse of the finite erasure test and the exact degree open.
