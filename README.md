# Uniform universal generators

Can one term reach a fixed expression containing **any closed term** you choose? The target must occur literally, even if it can still reduce. [Statman asked TLCA 10](https://tlca.di.unito.it/opltlca/problem10.pdf). [Xuyang Peng solved it](https://hexagonmath.org/pdf/2612.01327v1#page=2) for weak SK and SKI (**no**), lambda β (**yes**) and lambda βη (**yes**).

**Our extension.** When each symbol can have several rules, deciding whether such a generator exists is **Σ⁰₃-complete** for one hole and for repeated identical holes. This is the third Turing jump. Checking a given source and pattern is Π⁰₂-complete, one jump lower.

[Read the degree paper](degree/degree.pdf) · [LaTeX](degree/degree.tex) · [Full proof](degree/details.pdf) · [Lean reduction](weak/RowResult.lean#L41-L96)

**Four symbols suffice** when we can choose their rules. The [four-symbol proof](packing/packing.pdf) works with positive arities and without copying an argument. It covers any prescribed positive hole count. Lean checks the [compiler operations](weak/Pack.lean). The argument about every possible reduction order and the degree calculation are ordinary mathematics.

**Restricted switches.** Keep S, K and I fixed. Given a closed SKI term M, let Z choose between `M K` and `M (K I)`, either immediately or when given an argument. For each version, [one hole and repeated holes agree on every input](weak/PlugOnce.lean). The problem is [at least as hard as halting and in Σ⁰₃](four/four.pdf). Both versions agree on [two finite tests](four/four.pdf#page=5). [The unary problem reduces to the immediate one](four/four.pdf#page=7). The [extra cases](four/four.pdf#page=8) have rules `Z → a | B`, with `a` fixed to `K`, `S` or `I`. The [case where B implements the rule of a](four/four.pdf#page=9) fails. These comparisons are on paper.

**A limit of finite tests.** [One input](four/four.pdf#page=10) generates in context for both switches, yet neither can expose a variable and also erase it completely. This [paper proof](research/claims/C044.md) rules out one proposed classification. Even on inputs where both finite tests fail, the problem is [at least as hard as halting](four/four.pdf#page=12). The [exact degree](research/claims/C028.md) and the smallest alphabet for general hardness remain open.

With **one rule per symbol**, a nonempty finite system works exactly when its rules can be ordered as `A₁ → A₂ → … → Aₙ → A₁ A₁`. [Lean decision test](weak/Classification.lean) · [Ground systems with competing rules](choice/ground.md)

## Papers

[Download all LaTeX sources](https://raw.githubusercontent.com/mhenglein/TLCA-10-uniform-universal-generators/main/papers/tlca-10-sources.zip) · [Build instructions](papers/README.md) · [Publication checks](reviews/publication.md)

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
| Four symbols suffice for the third jump | [LaTeX](packing/packing.tex) | [PDF](packing/packing.pdf) |
| SKI with a choice, working paper | [LaTeX](four/four.tex) | [PDF](four/four.pdf) |

## Reproduce

Use Git, Lean 4.36.0 and Python 3.10+. The first two commands fetch [Peng’s pinned library](sources/README.md). For the papers use [Tectonic 0.17.0](papers/README.md).

```sh
./weak/verify.sh
./lambda/verify.sh
python3 -B packing/check.py
papers/build.sh
```

[Exact problem](research/problem.md) · [Results and limits](STATE.md) · [Claim index](research/INDEX.md) · [Sources](sources/README.md) · [Reviews](reviews/four.md) · [Kernel replay](results/response.log) · [Contributing](CONTRIBUTING.md)
