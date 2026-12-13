# Review of the exit counterexample

13 December 2026. A worker built the SK witness at c61c25c. The integrator added the pairwise and no-common-reduct proofs at 0a09cb1. A separate read-only Codex reviewer inspected [Boundary.lean](../weak/Boundary.lean) with the application to recursive rules and found no unresolved defect.

- The local I abbreviates S K K. The proof of closedness uses the SK flag. There is no primitive I step. Expanding H H produces B (H H) K. Applying to t yields M (K t) by the checked B computation.
- The normal, pairwise distinct Pᵢ are the right arguments of the inner M Pᵢ. The right arguments of the outer K K (M Pᵢ) are the entire M Pᵢ. These latter arguments do have a common conversion class and are distinct as syntax. Confusing the two positions would give a false counterexample to C006.
- Every finite pair joins by confluence from M S. If a single Z worked for the entire family, C006 at the bare hole would give a finite cover of all Pᵢ. This contradicts uniqueness of their normal forms. K erases the larger terms without providing that Z.

The [combined replay](../results/extension.log) at dffc702 checks all eight selected roots for this example. The three explicit paths and pairwise join use no axioms. The example does not generate arbitrary targets.
