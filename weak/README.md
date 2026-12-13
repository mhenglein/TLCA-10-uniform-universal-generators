# A finite set of tests for each term

Run `./weak/verify.sh` from the repository root with Git, Python 3.9+ and Lean 4.36.0 on PATH. The first run fetches [Peng's Lean library](https://github.com/Galuisss/double-fixed-points-and-uniform-universal-generators/tree/075d307f1acc50eb6585c66221867a56ddab7cd6). No mathlib is required. The [clean run](../results/weak.log) includes Lean kernel replay and Nanoda. The script rejects missing roots, changed upstream names and unexpected axioms.

## What Lean checks

[RankProof.markerBound](Lift.lean#L96-L101) gives one bound for every fixed pair X and C. The same bound covers both bases. Neither X nor C has to be closed. For every i at or above the bound, X cannot reduce to C[K K Pᵢ], where P₀ = S and Pᵢ₊₁ = K Pᵢ. [noSK and noSKI](Lift.lean#L110-L116) follow. One hole is built into the context type. The bare hole is allowed. Every step is a forward contraction.

| File | Role |
| --- | --- |
| [Budget](Budget.lean) | A rank gives a finite set of indices for each term. Reduction can only remove indices. A fixed budget protects every sufficiently large index. |
| [Events](Events.lean) | For each selected head contraction, value is the largest successful index plus one, or zero if none succeeds. A pending slot can also satisfy a test. |
| [Project](Project.lean) | The word records values in head order. A projection sends later positive observations back to earlier ones and exactly matches all sufficiently high values. |
| [Rigidity](../trace/Rigidity.lean) | Bound the first positive value on an intermediate word using a common subsequence. |
| [Detour](Detour.lean) | Visit tests a reachable intermediate term with an exit shared with a small source. Permanently pending tests all hold on one argument. |
| [Lift](Lift.lean) | Lifted keeps Visit indices above a cutoff for the small pool. This gives a rank that can detect a marker one layer farther out. |
| [Controls](Controls.lean) | Exercise closedness, identity, duplication, reduction inside an argument and a stuck open head. |

## Dependency boundary

The [inventory](weakcl.txt) names all WeakCL names in the six-root export, including generated names. It includes Peng's syntax and markers, disjoint developments, confluence, finite bounds, head steps, spine transport and the permanently pending argument lemma. The build imports WeakCL.Occurrences, which **builds** WeakCL.Replacement transitively. The exported proof **uses** no conversion-class control, finite replacement theorem, event counting comparison or upstream impossibility theorem. See the [audit and review](../reviews/lift.md). The proof shares ideas and infrastructure with Peng.
