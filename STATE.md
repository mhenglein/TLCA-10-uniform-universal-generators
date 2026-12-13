# Research state

[Peng settled TLCA 10](sources/README.md). This repository studies shorter proofs and stronger results in weak combinatory logic. The [companion paper](extensions/factors.pdf) develops two extensions. [Clean replay of 36 roots](results/extension.log).

- [C006](research/claims/C006.md) bounds both factors of a reachable application with a fixed local reduct, up to SKI conversion. The uniform version yields Peng's Theorem 8.2. The [review](reviews/factors.md) distinguishes the scopes.
- [C007](research/claims/C007.md) rules out a common outside exit or pairwise joins as substitutes. [Review](reviews/boundary.md).
- [C008](research/claims/C008.md) covers finite recursive rule systems with a K realizer or with an erasable argument and an arity of at least two. Repeated holes are allowed. [Review](reviews/signatures.md).
- [C004](research/claims/C004.md) excludes any fixed one-hole context in weak SK and SKI. The proof uses [finite ranks](research/claims/C002.md) and the [order lemma](research/claims/C003.md). [Checked sources](weak/README.md) and [review](reviews/lift.md).
- [C001](research/claims/C001.md) gives a checked branching lambda generator. [Integration and verification](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/1) at e7d18d1.

## Limits

The finite list is existential. The results give sufficient conditions for impossibility. A complete classification of finite systems, in particular systems without erasure, remains outside these claims. The nullary example shows why a restriction matters. The original problem statement is unchanged.

[Issues](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues?q=is%3Aissue) record ownership and revisions. The [paper](negative/ranks.pdf) follows the finite tests. The [comparison](research/approaches/A005.md) explains the difference in scope. No priority claim is made.
