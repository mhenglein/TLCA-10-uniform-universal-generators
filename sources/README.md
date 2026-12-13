# Sources and scope

Checked 13 December 2026. The external papers remain at their publishers.

- R. Statman, [TLCA 10](https://tlca.di.unito.it/opltlca/problem10.pdf), p. 1, submitted 1993, updated 4 February 2014. It asks for forward reduction in one fixed context. The [anthology](https://tlca.di.unito.it/opltlca/opltlcase2.html) predates Peng.
- [RTA 54](https://www.cs.tau.ac.il/~nachum/rtaloop/problems/54.html), June 1993, also [More Problems in Rewriting, p. 473](https://www.cs.tau.ac.il/~nachum/papers/LNCS/MoreProblems.pdf#page=6). An arbitrary superterm can depend on the target. Uniform generation fixes the context. The page attributes the restricted P □ obstruction to a 1992 technical report.
- R. Statman, [Some examples of non-existent combinators](https://doi.org/10.1016/0304-3975%2893%2990096-C), TCS 121 (1993), pp. 441-448. The publisher metadata and abstract were accessible. The restricted result is reported from TLCA and RTA. We did not verify the full article or 1992 report.
- X. Peng, [Double Fixed Points and Uniform Universal Generators](https://hexagonmath.org/pdf/2612.01327v1), 12 December 2026, preprint v1. PDF SHA-256 990d1f7bac5f591527524ddb4b091c4d9400158a80b9d50ddc94edefc63ff281. Theorem 1.3 on p. 2 answers all three questions. Section 7, pp. 15-17, supplies the cycle and directed enumeration. Section 8, pp. 18-21, gives finite control, projection and the counting argument. Table 1 on p. 23 maps the results to Lean.
- Peng's [pinned Lean source](https://github.com/Galuisss/double-fixed-points-and-uniform-universal-generators/tree/075d307f1acc50eb6585c66221867a56ddab7cd6) supplies [the lambda statements](https://github.com/Galuisss/double-fixed-points-and-uniform-universal-generators/blob/075d307f1acc50eb6585c66221867a56ddab7cd6/Uniform.lean#L55-L67) and [the weak statements](https://github.com/Galuisss/double-fixed-points-and-uniform-universal-generators/blob/075d307f1acc50eb6585c66221867a56ddab7cd6/WeakCL.lean). Both checkers fetch that commit. No upstream files are relicensed here.

## What changed in the weak proof

[Peng, Section 8](https://hexagonmath.org/pdf/2612.01327v1#page=18) starts with disjoint contractions and the erasing family. Lemma 8.1 is the finite replacement lemma. Theorem 8.2 controls terms and contexts varying within a finite collection of subterm conversion classes at fixed depth. Lemma 8.4 projects the head computation. Sections 8.3 and 8.4 force late events and compare counts. The [rank argument](../negative/README.md) retains the common exit and projection idea. It proves the desired fixed-pair result directly. See the [list of Lean dependencies](../weak/weakcl.txt).

The preprint was rechecked against the hash above on 13 December. A search for "uniform universal generators" with Peng, SKI, Lean, Statman and TLCA 10 found no additional paper needed to justify this proof. Indexing of recent work is incomplete. We make no claim to priority for the proof method.
