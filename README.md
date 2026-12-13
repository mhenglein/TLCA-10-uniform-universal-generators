# Uniform universal generators

Can one term reduce to a fixed expression containing any closed term you choose? [Xuyang Peng solved TLCA 10](https://hexagonmath.org/pdf/2612.01327v1#page=2) in December 2026.

## How hard is it to find a fixed context?

**One hole and repeated holes are both Σ⁰₃-complete.** This is the third Turing jump. The tests can disagree on a particular table, but they have the same degree of undecidability. Each exact positive hole count has that degree too. Given the source and pattern, checking that pair is Π⁰₂-complete, one jump lower.

[Four-page paper](degree/degree.pdf) · [Read online](degree/README.md) · [Full proof](degree/details.md) · [Lean equivalences](weak/RowResult.lean#L41-L96) · [Independent readings](reviews/degree.md) · [Clean replay](results/degree.log)

The printer can build any tree. To finish it needs enough pulses from a program on one fixed input. A countdown that gives exactly i pulses on input i will always fall short for some tree. A program that keeps signalling on one input succeeds. The proof handles every possible source, including terms built from the printer's own helpers.

For hardness we can fix the alphabet and every choice rule. Only the number of zeros in one deterministic rule varies. Even with unrestricted sources, [no computable bound](research/claims/C024.md) on the smallest working context exists. Lean checks the [program-to-table reduction](research/claims/C025.md). The [arithmetic hierarchy proof](research/claims/C023.md) uses ordinary computability. Run `./weak/verify.sh` with Git, Python 3.9+ and Lean 4.36.0.

## What changes when a symbol has several rules?

**There is no algorithm that decides the question in general.** Four symbols suffice, even when every symbol takes at least one argument. Keep the usual S, K and I. Give Z the two rules below, where M is any closed SKI tree.

    Z x → M K x     |     M (K I) x

If M reduces to I, the term Z a b can select either a or b. One closed generator then reaches all trees. If no reduct of M stops at the head, even a fixed pattern with repeated holes fails. A program reading its own code can force the opposite of a proposed classifier’s answer.

[Four-page paper](choice/choice.pdf) · [Read online](choice/README.md) · [Lean theorem](weak/UnaryChoice.lean#L135-L148) · [Review](reviews/choice.md) · [Clean verification](results/choice.log)

**When every symbol takes zero arguments, a finite test works.** The [Python tool](choice/ground.md) returns witnesses. The [Lean criterion](weak/ChoiceGroundAction.lean#L79-L99) proves the underlying equivalence. The [examples](weak/ChoiceGroundChecks.lean) distinguish all three questions.

| Alternative rules | Closed source reaches all trees directly | One fixed hole | Repeated holes allowed |
| --- | --- | --- | --- |
| A → AA | Yes | Yes | Yes |
| A → AA or AB or BA or BB, B → BB | No | Yes, A □ | Yes |
| A → AA or BB, B → AB or BA | No | No | Yes, □ □ |

In the last row, reductions preserve the parity of the B leaves. Filling one hole with A or B changes that parity. Two copies of any tree always have even parity.

**[All 1,024 two-symbol tables](choice/binary.md)** with bodies of one or two leaves have a short counting proof. After removing duplicate and identity rules, 639 admit a direct generator, 79 need a surrounding context but only one hole, 2 require repeated holes and 304 fail all three tests. The two exceptions differ only by swapping A and B. [Check every table](choice/check_binary.py).

[Exact scope](research/claims/C015.md) · [Machine model](weak/Machine.lean) · [Earlier 142 statements](weak/README.md#competing-rules)

## Which systems work with one rule per symbol?

**Exactly the chains of constants that end by making two copies of the first symbol.** Start with A → B and B → A A. From A we can stop at either symbol or split and continue independently on both sides. We get every closed tree, including every t in the nontrivial context □ A.

[Seven-page paper](classification/classification.pdf) · [Read online](classification/README.md) · [Lean theorem and test](weak/Classification.lean) · [Proof review](reviews/classification.md) · [Fresh verification](results/classification.log)

Take a nonempty finite alphabet, one unconditional rule per symbol and ordinary forward reduction anywhere in a tree. Each rule takes a fixed number of arguments. Its right side can drop, copy, rearrange or apply them, and call any symbols recursively. **If any symbol takes even one argument, no uniform generator exists.** When all take zero arguments, the complete list of rules must have this form after renaming.

    A₁ → A₂ → … → Aₙ → A₁ A₁

The result allows open sources and a fixed pattern with any positive number of identical holes. For every nonempty system that works, a single symbol and exactly one hole suffice. With no symbols there are no closed targets, so the open-source formulation holds vacuously. [Full statement and limits](research/claims/C010.md).

| Rules | Result |
| --- | --- |
| D → D D | Yes. Every leaf can split. |
| A → B, B → A A | Yes. A can also stop at B. |
| A → B, B → A B | No. The right child can never return to A. |
| F x → F x x | No. Copying without erasure still fails. |
| Weak SK or SKI | No. Each has a positive-arity rule. |

Run `./weak/verify.sh` with Lean 4.36.0, Git and Python 3.9+. The [example](weak/README.md#exact-classification) runs the decision test. The proof checks both directions, including why at most n atomic steps per starting symbol suffice. Competing rules for one symbol and matching inside an argument are outside this theorem.

## Earlier extensions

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

## Papers

[Build the papers](papers/README.md) with `DEJAVU_DIR=/path/to/dejavu papers/build.sh`. Each source uses the [shared LaTeX style](papers/tlca.sty).

| Paper | Editable source | Read |
| --- | --- | --- |
| The lambda cases | [LaTeX](lambda/branch.tex) | [PDF](lambda/branch.pdf) |
| A rank proof for SK and SKI | [LaTeX](negative/ranks.tex) | [PDF](negative/ranks.pdf) |
| Finite factors in weak reduction | [LaTeX](extensions/factors.tex) | [PDF](extensions/factors.pdf) |
| Deterministic systems | [LaTeX](classification/classification.tex) | [PDF](classification/classification.pdf) |
| Competing rules | [LaTeX](choice/choice.tex) | [PDF](choice/choice.pdf) |
| Two-symbol counting proof | [LaTeX](choice/binary.tex) | [PDF](choice/binary.pdf) |
| Degree of uniform generation | [LaTeX](degree/degree.tex) | [PDF](degree/degree.pdf) |
| Full degree proof and compiler | [LaTeX](degree/details.tex) | [PDF](degree/details.pdf) |

[Exact problem](research/problem.md) · [Research state](STATE.md) · [Index](research/INDEX.md) · [Sources](sources/README.md) · [Contributing](CONTRIBUTING.md)
