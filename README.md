# Uniform universal generators

Can one term reach a fixed expression containing **any closed term** you choose? The target must occur literally, even if it can still reduce. [Statman asked TLCA 10](https://tlca.di.unito.it/opltlca/problem10.pdf). [Xuyang Peng solved it](https://hexagonmath.org/pdf/2612.01327v1#page=2) for weak SK and SKI (**no**), lambda β (**yes**) and lambda βη (**yes**).

**Our extension.** When each symbol can have several rules, deciding whether such a generator exists is **Σ⁰₃-complete** for one hole and for repeated identical holes. This is the third Turing jump. Checking a given source and pattern is Π⁰₂-complete, one jump lower.

[Read the degree paper](degree/degree.pdf) · [LaTeX](degree/degree.tex) · [Full proof](degree/details.pdf) · [Lean reduction](weak/RowResult.lean#L41-L96)

**Four symbols suffice** when we can choose their rules. The [four-symbol proof](packing/packing.pdf) works with positive arities and without copying an argument. It covers any prescribed positive hole count. The minimum alphabet size remains open. Lean checks the [compiler operations](weak/Pack.lean). The argument about every possible reduction order and the degree calculation are ordinary mathematics.

**Restricted switches.** Keep S, K and I fixed. Let Z choose between `M K` and `M (K I)` for a closed SKI input M, either immediately or after receiving an argument. [Working paper](four/four.pdf) · [LaTeX](four/four.tex) · [Guide](four/README.md)

For both versions [all positive hole counts agree](weak/PlugOnce.lean). Each problem is [at least as hard as halting and in Σ⁰₃](four/four.pdf). The [exact degrees](research/claims/C028.md) remain open.

[Testing a supplied source](research/claims/C104.md) is Π⁰₂-complete even with one fixed M and one fixed proper pattern for each positive hole count. That M always admits a generator. [Lean checks the ordinary reduction bound](weak/RightSlot.lean).

[One obstruction applies to every input](research/claims/C106.md). Give both branches the same list of distinct fresh variables. If they can reach a common term for even one list length, generation fails. Passing this test is insufficient.

**What if a branch returns an input?** Suppose it returns exactly the qth input on a list of r fresh variables. If the other branch also responds or can never reach a partial head on that list, [Theorem 35.2](four/four.pdf#page=101) gives an exact test. Two projections generate exactly when their positions or list lengths differ. For each fixed projection the promised problem has the halting degree. [Proof and limits](research/claims/C092.md) · [Parts checked in Lean](research/claims/C093.md)

**What if the other branch erases m inputs and then loops?** Supply fresh variables until a variable answers. Repeat on its arguments, stopping at a head among the first m root inputs. On [finite trees](four/four.pdf#page=115), generation holds exactly when such a head occurs. The promised problem has the halting degree. [Some infinite trees](four/four.pdf#page=120) have a finite proof of failure, including the recursive answer `A v y →* y (A v)` for m = 1. These are paper proofs. [Lean checks one key lemma](weak/OldSteps.lean#L95-L104).

**The schedule can vary freely** if every public answer needs at least one new input and calls the last new one. [C105](research/claims/C105.md) gives the same test and the halting degree, allowing infinite branches and calls that never answer. [Ordinary proof](notes/2026-12-14-gates-fresh.md)

**Even a fixed schedule can encode halting.** With the same eraser, suppose every call on the other branch answers with one argument. At depth n it needs exactly m+1+n new inputs. The first answer uses the last new input. Each later one uses either the last new input or the very first input. Generation holds exactly when the very first input ever answers. [Theorem 40.6](four/four.pdf#page=127) proves the halting degree on this promise. [Proof and example](research/claims/C101.md)

The [guide to the switch results](four/README.md) covers [later responses](research/claims/C091.md), [necessary conditions when neither branch responds](research/claims/C089.md) and [an exact test for two lists](research/claims/C087.md). These results leave arbitrary closed M open.

With **one rule per symbol**, a nonempty finite system works exactly when its rules can be ordered as `A₁ → A₂ → … → Aₙ → A₁ A₁`. [Lean decision test](weak/Classification.lean) · [Ground systems with competing rules](choice/ground.md)

**Ordinary weak SKI.** [One estimate](extensions/factors.pdf#page=4) controls every initial segment and every argument of an application at once, even with arbitrarily many arguments. This gives a short proof of Peng's negative result. [Hypotheses and converse](research/claims/C067.md) · [Lean proof](weak/SpineSource.lean#L225-L288)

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
python3 -B scripts/check.py --experiments
papers/build.sh
```

[Exact problem](research/problem.md) · [Results and limits](STATE.md) · [Claim index](research/INDEX.md) · [Sources](sources/README.md) · [Reviews](reviews/four.md) · [Kernel replay](results/old.log) · [Contributing](CONTRIBUTING.md)
