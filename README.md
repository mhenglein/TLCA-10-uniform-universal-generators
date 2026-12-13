# Uniform universal generators

Can one term reduce to a fixed expression containing any closed term you choose? [Xuyang Peng solved TLCA 10](https://hexagonmath.org/pdf/2612.01327v1#page=2) in December 2026.

| System | Answer | What this repository adds |
| --- | --- | --- |
| Lambda β | Yes | [A generator with three stack operations](lambda/README.md) |
| Lambda βη | Yes | The same generator and reduction paths |
| Weak SK and SKI | No | [Research on a shorter obstruction](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/2) |

For every closed N the generator reaches (λz.M) N and returns to M in one step. It can leave a redex inside N untouched. It chooses instructions by reduction order, without encoding or interpreting an instruction list.

Run `./lambda/verify.sh` with Git and Lean 4.36.0. It fetches Peng's pinned library, checks the [construction](lambda/Branch.lean) and [comparison theorem](lambda/Check.lean), then replays the exported proofs in Lean and Nanoda. The [review](reviews/branch.md) explains the dependencies.

[Exact problem](research/problem.md) · [Research state](STATE.md) · [Index](research/INDEX.md) · [Sources](sources/README.md) · [Contributing](CONTRIBUTING.md)
