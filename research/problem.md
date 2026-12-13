# TLCA 10. Uniform universal generators

In each system separately, do there exist a finite term M and a fixed context C other than the hole such that for every closed term N there is a finite reduction M ↠ C[N]?

The arrow allows zero or more contractions. The length and choices of steps can depend on N. The source and context cannot. We need the actual syntax, including any redexes. For instance K K N reduces to K for all N, which would make a question about convertibility trivial.

- Weak SK terms are binary applications of S, K and variables. SKI adds I. Closed terms have no variables. At any position contract K a b to a, S a b c to a c (b c), and in SKI contract I a to a. The hole can occur on either side of any application.
- Lambda terms use variables, applications and abstractions modulo renaming of bound variables. Beta substitutes the argument without capture. Beta-eta also permits λx.f x to contract to f when x is not free in f. Both allow reduction at all positions. Our one-hole contexts include abstractions. Inserting a closed term cannot capture a free variable.

The [original statement](https://tlca.di.unito.it/opltlca/problem10.pdf) specifies closed N. It does not separately demand closed M or spell out hole multiplicity and binding. The positive witness is closed with a single hole outside binders. The negative theorem covers open sources and arbitrary fixed applicative contexts, even the bare hole. Several occurrences of the same hole are covered by erasing all but one marker. No claim concerns arbitrary extra primitive combinators.

[Peng, theorem 1.3](https://hexagonmath.org/pdf/2612.01327v1#page=2) answers yes in both lambda cases and no in both standard combinatory bases. See [sources](../sources/README.md). The research question here is how simply these answers can be proved.
