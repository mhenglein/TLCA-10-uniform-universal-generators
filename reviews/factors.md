# Review of finite factors

13 December 2026. A separate read-only Codex reviewer checked the statements and proof at bbc9368. The integrator compared the quantifiers to the final tree at dffc702. The files BoundsExt, Factors and Controlled agree at these revisions. This is an internal review.

- **Direction and location.** Only X reduces to C[A B]. The exit must start at A B itself. Erasure K Z B → Z leaves B arbitrary without the first path. The outer-only exit fails even with a fixed source in [C007](../research/claims/C007.md).
- **Sides of the join.** Source survives reduction by commuting a cheap path past an arbitrary path. Exit survives prepending an arbitrary path. Swapping the two conditions would invalidate the layer induction. A budget can be raised, so the finite pools for the two positions can be combined.
- **Two factors.** Prefix 1 selects A. Pending at zero selects B. The first contraction crossing a longer prefix exposes a proper partial application of S, K or I. The consumed arguments have the required suffix bound. If there is no crossing, subterm control at the end of the cheap path suffices.
- **Comparison.** Only the corollary for controlled families needs the replacement table. Including K in the control list covers the local exit for Peng's markers. Distinct payloads cannot share a representative.
- **Limits.** The list depends on the fixed triple, or on the uniform hypotheses. It is existential. Even with weak SK on the first path the conclusion is SKI conversion. No step assumes closed inputs. The reviewer found no unresolved defect.

## Checks

The reader did no build. The integrator ran [the standalone checker](../weak/verify.sh) from a clean clone at dffc702. [Log](../results/extension.log). The original export still has 158 WeakCL names. The combined export has 188. The [additional names](../weak/extension-names.txt) include conversion and control definitions and their elementary lemmas. There is no call to Peng's finite replacement, finite control, counting or negative theorem. Passing the combined export to the original inventory check was rejected as expected. The two kernels accepted 2,519 declarations. Only propext, Classical.choice and Quot.sound occur as axioms in the union.

As negative tests, supplying the six-root export to the expanded checker failed with missing roots. Removing axiom records from a disposable copy of the full export failed the exact axiom check. Neither test modified the source. The name `Interval.admit` in Factors.lean denotes a proved structural lemma assigning a budget to a context. Its proof is exported and replayed.
