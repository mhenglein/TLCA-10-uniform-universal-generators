# Uniform universal generators

Can one source X reach C[t] for **every closed term t**, with one fixed context C other than the hole? The endpoint must be literal, even if it can still reduce. [Statman asked TLCA 10](https://tlca.di.unito.it/opltlca/problem10.pdf). [Xuyang Peng proved](https://hexagonmath.org/pdf/2612.01327v1#page=2) **no** for weak SK and SKI and **yes** for lambda β and βη.

## Exact degrees for the two SKI switches

[Read the theorem and proof](four/four.pdf#page=132) · [LaTeX](four/four.tex) · [Lean](weak/TerminalNumbers.lean#L47-L143) · [Guide](four/README.md) · [Reproduce](#reproduce)

Keep S, K and I fixed. In each hardness result only the closed ordinary SKI input M varies. Add one fresh symbol Z with two alternative rules. Each contraction chooses independently.

- The **nullary** switch lets Z become `M K` or `M (K I)`.
- The **unary** switch lets `Z x` become `M K x` or `M (K I) x`.

Both switches have [the same exact degrees](research/claims/C109.md) for one hole and [each positive number of identical holes](weak/PlugOnce.lean). Existence has the same degree when C may choose the count. Targets include all closed four-letter terms, even bare Z.

| Question | Arithmetic class | Turing degree |
| --- | --- | --- |
| Do some X and proper C work for all targets? | Σ⁰₃-complete | Third jump, 0‴ |
| Can we choose C for one particular fixed closed X? | Σ⁰₃-complete | Third jump, 0‴ |
| Does a supplied pair work, [even one particular fixed pair](weak/TerminalCandidate.lean)? | Π⁰₂-complete | Second jump, 0″ |

**Even the input can be in normal form.** In [Theorem 46.1](four/four.pdf#page=150) one fixed context receives `K`, `S K`, `S (S K)`, and so on. No part of the resulting program can reduce until an argument arrives. Both degrees already occur on this one sequence, with one input at each sufficiently large odd size. [Claim](research/claims/C116.md) · [Lean](weak/TerminalNormalMatrix.lean#L24-L103) · [Checks and prior work](reviews/normal116.md) · [119-root log](results/terminal-normal.log)

**Open.** [Can one M succeed only with the immediate choice?](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/110) Applied success implies immediate success on that M. Equal degrees alone do not prove the converse.

<details>
<summary>Proof idea, examples, pattern size and special cases</summary>

The proof uses two commands. One counts. The other checks the count. A successful row of the arithmetic problem supplies one fixed pattern. If every row fails, a bound on unfinished calls rules out every source and pattern.

[Worked example](four/four.pdf#page=136) · [Proof notes](notes/2026-12-14-gates-terminal.md) · [Review of §42](reviews/gates109.md#clean-replay-for-the-full-article-15-december-2026)

[Lean checks the direct reduction](weak/TerminalMatrix.lean#L137-L171) from any primitive recursive expression to a closed SKI input. [Theorem 45.1](four/four.pdf#page=148) gives the construction. The paper uses Kleene’s normal form theorem to obtain such an expression and proves the degree statements. [Scope and replay](reviews/matrix115.md)

[Theorem 47.1](four/four.pdf#page=154) gives the [Lean tests on numbers](weak/TerminalNumbers.lean#L47-L92). One number records which step to take at each stage. [Try a worked example](reviews/paths117.md#run-the-numerical-example) · [Exact scope](research/claims/C117.md)

**How big must the pattern be?** [Theorem 43.1](four/four.pdf#page=142) allows an arbitrarily large source. The worst-case minimum pattern size eventually exceeds every total function computable with the second jump. A bound that must return on all inputs needs the third jump. If given only positive inputs, the second jump is necessary and sufficient. [Exact statement](research/claims/C113.md) · [Lean extraction](weak/TerminalReadout.lean#L102-L130) · [Checks](reviews/pattern113.md)

[Varying the source alone](research/claims/C104.md) also gives Π⁰₂-completeness at one fixed M and one fixed proper pattern for each count. [Lean checks the ordinary reduction bound](weak/RightSlot.lean).

[One obstruction applies to every input](research/claims/C108.md). If the two branches have βη-convertible lambda interpretations, generation fails. This includes [agreement on any one list of fresh variables](research/claims/C106.md).

**What if a branch returns an input?** Suppose it returns exactly the qth input on a list of r fresh variables. If the other branch also responds or can never reach a partial head on that list, [Theorem 35.2](four/four.pdf#page=101) gives an exact test. Two projections generate exactly when their positions or list lengths differ. For each fixed projection the promised problem has the halting degree. [Proof and limits](research/claims/C092.md) · [Parts checked in Lean](research/claims/C093.md)

**What if one branch erases m inputs and then loops?** For Kᵐ Ω with m ≥ 1, [C107](research/claims/C107.md) gives the halting degree for **every** opposing program A. Give A the first m variables. Allow ordinary reductions, appending fresh variables and selecting an argument whenever a later variable is at the head. Generation holds exactly when one of the first m variables can reach the head.

[Ordinary proof](notes/2026-12-14-gates-closures.md) · [Review](reviews/gates104.md) · [Finite examples](experiments/records/E104.md) · [Earlier proof for finite trees](four/four.pdf#page=115) · [Fixed schedule](four/four.pdf#page=127)

The [guide to the switch results](four/README.md) covers [later responses](research/claims/C091.md), [necessary conditions when neither branch responds](research/claims/C089.md) and [an exact test for two lists](research/claims/C087.md).

</details>

<details>
<summary>Other results on finite rule systems and weak SKI</summary>

**Our extension.** When each symbol can have several rules, deciding whether such a generator exists is **Σ⁰₃-complete** for one hole and for repeated identical holes. This is the third Turing jump. Checking a given source and pattern is Π⁰₂-complete, one jump lower.

[Read the degree paper](degree/degree.pdf) · [LaTeX](degree/degree.tex) · [Full proof](degree/details.pdf) · [Lean reduction](weak/RowResult.lean#L41-L96)

**Four symbols suffice** when we can choose their rules. The [four-symbol proof](packing/packing.pdf) works with positive arities and without copying an argument. It covers any prescribed positive hole count. The minimum alphabet size remains open. Lean checks the [compiler operations](weak/Pack.lean). The argument about every possible reduction order and the degree calculation are ordinary mathematics.

With **one rule per symbol**, a nonempty finite system works exactly when its rules can be ordered as `A₁ → A₂ → … → Aₙ → A₁ A₁`. [Lean decision test](weak/Classification.lean) · [Ground systems with competing rules](choice/ground.md)

**Ordinary weak SKI.** [One estimate](extensions/factors.pdf#page=4) controls every initial segment and every argument of an application at once, even with arbitrarily many arguments. This gives a short proof of Peng's negative result. [Hypotheses and converse](research/claims/C067.md) · [Lean proof](weak/SpineSource.lean#L225-L288)

</details>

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
| SKI with a choice, including the exact degrees | [LaTeX](four/four.tex) | [PDF](four/four.pdf) |

## Reproduce

Use Git, Lean 4.36.0 and Python 3.10+. The three Lean scripts fetch [Peng’s pinned library](sources/README.md). For the papers use [Tectonic 0.17.0](papers/README.md).

```sh
./weak/verify-terminal.sh
./weak/verify.sh
./lambda/verify.sh
python3 -B packing/check.py
python3 -B scripts/check.py --experiments
papers/build.sh
```

**Reproduce from a clean checkout.** For a receipt covering the repository tests and experiments, use `python3 -B scripts/reproduce.py --output ../TLCA-10-receipt` with a new output directory. The optional `--formal` flag adds the [Lean 4.33.1 infrastructure test](formal/README.md). The three Lean 4.36.0 commands above check the mathematical proofs.

[Exact problem](research/problem.md) · [Results and limits](STATE.md) · [Claim index](research/INDEX.md) · [Sources](sources/README.md) · [Reviews](reviews/four.md) · [Switch replay](results/terminal-paths.log) · [Weak replay](reviews/pattern113.md#clean-replay-on-15-december-2026) · [Lambda replay](reviews/gates109.md#clean-replay-for-the-full-article-15-december-2026) · [Earlier weak log](results/old.log) · [Contributing](CONTRIBUTING.md)
