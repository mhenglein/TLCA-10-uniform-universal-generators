# Uniform universal generators

Can one term reduce to a fixed expression containing any closed term you choose? [Xuyang Peng solved TLCA 10](https://hexagonmath.org/pdf/2612.01327v1#page=2) in December 2026.

## A rank proof for weak SK and SKI

[Read the four-page paper](negative/ranks.pdf) · [Read online](negative/README.md) · [Check the Lean proof](weak/README.md) · [Review](reviews/paper.md)

K K S and K K (K S) both reduce to K. Extend the list by nesting more copies of K around S. We prove that one fixed source can reach only finitely many entries in this list at any fixed hole. The proof assigns a finite set of indices to every term. Reducing the term can only remove indices.

The paper gives a self-contained argument. It keeps Peng's markers and head projection idea. An order argument and a cutoff for each finite pool replace finite replacement and the comparison of two event counts. The [Lean proof](weak/Lift.lean) uses [general lemmas from Peng](reviews/lift.md). Run `./weak/verify.sh` with Git, Python 3.9+ and Lean 4.36.0. It fetches the pinned library, checks the dependencies, then replays the proofs with Lean and Nanoda.

## The two lambda cases

For both β and βη the answer is yes. For every closed N the [branching generator](lambda/README.md) reaches (λz.M) N and returns to M in one step. It can leave a redex inside N untouched. Reduction order selects the instructions. Run `./lambda/verify.sh` to check the [construction](lambda/Branch.lean) and [comparison theorem](lambda/Check.lean). The [review](reviews/branch.md) explains the dependencies.

[Exact problem](research/problem.md) · [Research state](STATE.md) · [Index](research/INDEX.md) · [Sources](sources/README.md) · [Contributing](CONTRIBUTING.md)
