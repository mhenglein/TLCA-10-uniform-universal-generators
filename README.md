# Uniform universal generators

Can one term reduce to a fixed expression containing any closed term you choose? [Xuyang Peng solved TLCA 10](https://hexagonmath.org/pdf/2612.01327v1#page=2) in December 2026.

## Two extensions

[Read the five-page paper](extensions/factors.pdf) · [Read online](extensions/README.md) · [Check the proofs](weak/README.md) · [Verification log](results/extension.log)

**Between two fixed terms, both factors range over finitely many conversion classes.** K K B reduces to K for any B. If one fixed source must reach K K B at one fixed hole, only finitely many B are possible up to conversion. [Theorem 1](research/claims/C006.md) allows the function to vary too. For fixed X, C and Z,

    X ↠ C[A B]     and     A B ↠ Z

put both A and B in a fixed finite set of weak SKI conversion classes. No term has to normalize. [A closed counterexample](research/claims/C007.md) shows why A B itself must have the common exit. It is insufficient for the whole C[A B] to reach it.

**Many finite recursive rule systems have no uniform generator.** [Theorem 2](research/claims/C008.md) applies when any rule has at least two arguments and any rule drops an argument. They can be different rules. It also applies when a closed term implements K on open arguments. The pattern can repeat the same hole. [Examples](weak/Examples.lean) include a system that cannot implement K and a positive case where the sole rule D → D D generates every closed tree.

These results extend the weak case. The [source notes](sources/README.md) credit Peng's method and explain what we checked for earlier results.

## A rank proof for weak SK and SKI

[Read the four-page paper](negative/ranks.pdf) · [Read online](negative/README.md) · [Check the Lean proof](weak/README.md) · [Review](reviews/paper.md)

K K S and K K (K S) both reduce to K. Extend the list by nesting more copies of K around S. We prove that one fixed source can reach only finitely many entries in this list at any fixed hole. The proof assigns a finite set of indices to every term. Reducing the term can only remove indices.

The paper gives a self-contained argument. It keeps Peng's markers and head projection idea. An order argument and a cutoff for each finite pool replace finite replacement and the comparison of two event counts. The [Lean proof](weak/Lift.lean) uses [general lemmas from Peng](reviews/lift.md). Run `./weak/verify.sh` with Git, Python 3.9+ and Lean 4.36.0. It fetches the pinned library, checks the dependencies, then replays the proofs with Lean and Nanoda.

## The two lambda cases

For both β and βη the answer is yes. For every closed N the [branching generator](lambda/README.md) reaches (λz.M) N and returns to M in one step. It can leave a redex inside N untouched. Reduction order selects the instructions. Run `./lambda/verify.sh` to check the [construction](lambda/Branch.lean) and [comparison theorem](lambda/Check.lean). The [review](reviews/branch.md) explains the dependencies.

[Exact problem](research/problem.md) · [Research state](STATE.md) · [Index](research/INDEX.md) · [Sources](sources/README.md) · [Contributing](CONTRIBUTING.md)
