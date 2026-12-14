# Uniform universal generators

Can one term reach a fixed expression containing **any closed term** you choose? The target must occur literally, even if it can still reduce. [Statman asked TLCA 10](https://tlca.di.unito.it/opltlca/problem10.pdf). [Xuyang Peng solved it](https://hexagonmath.org/pdf/2612.01327v1#page=2) for weak SK and SKI (**no**), lambda β (**yes**) and lambda βη (**yes**).

**Our extension.** When each symbol can have several rules, deciding whether such a generator exists is **Σ⁰₃-complete** for one hole and for repeated identical holes. This is the third Turing jump. Checking a given source and pattern is Π⁰₂-complete, one jump lower.

[Read the degree paper](degree/degree.pdf) · [LaTeX](degree/degree.tex) · [Full proof](degree/details.pdf) · [Lean reduction](weak/RowResult.lean#L41-L96)

**Four symbols suffice** when we can choose their rules. The [four-symbol proof](packing/packing.pdf) works with positive arities and without copying an argument. It covers any prescribed positive hole count. The minimum alphabet size remains open. Lean checks the [compiler operations](weak/Pack.lean). The argument about every possible reduction order and the degree calculation are ordinary mathematics.

**Restricted switches.** Keep S, K and I fixed. Let Z choose between `M K` and `M (K I)` for a closed SKI input M, either immediately or after receiving an argument. For both versions [all positive hole counts agree](weak/PlugOnce.lean). Each problem is [at least as hard as halting and in Σ⁰₃](four/four.pdf). The [exact degrees](research/claims/C028.md) remain open.

**When neither branch exposes an input.** Both must reach a fixed output on arbitrarily long lists of resets. They must also remain inequivalent after every number of fresh arguments. One argument can already make two distinct returning programs agree and rule out generation. [Theorem and example](four/four.pdf#page=88) · [Proof and limits](research/claims/C089.md) · [Lean checks and assumptions](research/claims/C090.md)

**When a branch answers later.** Even with the first response fixed at input `m+1` and the competitor fixed at `Kᵐ Ω`, a family of programs has the halting degree. [Theorem and example](four/four.pdf#page=97) · [Promise and limits](research/claims/C091.md)

**Which inputs must survive?** Suppose no branch can bring an input variable to the head. If generation works, some branch must retain inputs at positions `i, i+p, i+2p, …` through every reduction of every prefix containing them. [Testing pairs of positions](four/four.pdf#page=71) detects this property on returning programs. Even [retaining every position](four/four.pdf#page=77) is insufficient when the rival resets. [Lean proof of the cut](weak/ReadPositions.lean#L106-L113) · [Scope](research/claims/C084.md) · [Lean proof for the two lists](weak/ListRecover.lean#L94-L108)

**An exact test for two lists.** Give the same program the actual input list and a second list filled with one fixed term `F`. Let the other branch erase the inputs. Generation works exactly when an ordinary expression can return a variable on one command and erase it on `F`. For every closed `F` this gives the same test for both switches and all positive hole counts. The decision problem on `F` has the **halting degree**. [Theorem 32.1](four/four.pdf#page=80) · [One command](four/four.pdf#page=87) · [Proof and limits](research/claims/C087.md) · [Lean shift and count](research/claims/C088.md)

**Filtered commands.** With one reset branch, let the other store a program `s` and update it by `s ↦ s (F x)` on command `x`. For [the programs in Theorem 28.4](four/four.pdf#page=64), the exact degree is halting for both switches and every positive hole count. Generation works exactly when a caller can recover a fresh variable at the head from `F v`. The [necessary condition for all nonresponding choices](four/four.pdf#page=63) goes further. Some calls must need arbitrarily many inputs other than the reset. [Paper proof](research/claims/C080.md) · [Finite checks](experiments/records/E080.md) · [Lean prefix bound](weak/SparseWord.lean#L95-L101)

**Ordinary iteration has the halting degree.** Can infinitely many iterates `Dⁿ t` reach the same literal term `v`? [Theorem 24.1](four/four.pdf#page=53) gives a finite certificate. Count the `s` distinct subterms and `l` atom occurrences of `v`. More than `2^(s·l)` successful indices force a repeating pattern of hits. [Lean proof](weak/Period.lean#L76-L127) · [Why counting works](research/claims/C075.md)

[Corollary 24.5](four/four.pdf#page=54) settles two families of switches at the halting degree. One has [no responding branch](four/four.pdf#page=43). The other [saves a live call and changes its filter at each step](four/four.pdf#page=50), even opposite a fixed `K`, `S` or `I`. In both families this holds for either arity and every positive hole count. The proof for ordinary iteration fixes a single output. A generator must handle all closed outputs.

**Reading stored inputs.** If neither alternative returns an input at the head, generation forces a [finite test on one branch](four/four.pdf#page=69). Arbitrarily many positions must remain accessible after the program reaches a short argument list. The test permits a bounded number of extra inspections. [Why it is insufficient](research/claims/C082.md) · [Finite checks](experiments/records/E082.md)

[Theorem 25.2](four/four.pdf#page=55) limits what input positions and argument counts can encode. For a fixed output shape, finite tests of these data give a regular language. When the program [returns on reset inputs](research/claims/C077.md), [Theorem 26.1](four/four.pdf#page=57) extends this to finite tests of the whole symbolic tree. [Executable inputs](four/four.pdf#page=59) can already recognize any computably enumerable set of lengths on a prescribed sequence of instructions. The generator may choose its own inputs.

**Exact subfamilies.** The [two-path test](four/four.pdf#page=15) lets a variable survive if it receives an argument. [Lean](weak/Carrier.lean#L135-L202) checks sufficiency and agreement of the test across the two switches. The new [paper proof](four/four.pdf#page=17) shows necessity when one choice is a fixed letter and the other cannot reach an idle head after one fresh argument. [With that guarantee](four/four.pdf#page=21) the problem has the degree of halting. A [second promise](four/four.pdf#page=25) gives the same degree when one program resets and the other either exposes a variable, goes dark after finitely many inputs, or satisfies a finiteness condition on its prefixes.

**When one branch returns an input.** [A new promise](four/four.pdf#page=36) makes the two-path test exact for each primitive. Outside that promise, [every responding program](four/four.pdf#page=37) has a competitor that saves its entire call and stores the target separately. Generation succeeds even though the test fails. [Lean proof for both switches](weak/SavedResult.lean#L18-L34) · [Halting lower bound with the test always false](weak/SavedResult.lean#L65-L72)

[Theorem 19.1](four/four.pdf#page=40) gives the exact halting degree for a second implementation that saves the entire live call. The filter on its other slot must let an ordinary expression recover a fresh variable at the head. [Proof and hypotheses](research/claims/C069.md) · [Test cases](experiments/records/E069.md)

**A complete test for stored data.** Suppose one program resets and the other updates its state by `s ↦ x (F s)` on each input `x`. For [the programs in Theorem 17.2](four/four.pdf#page=28), any closed SKI filter `F` is allowed. Generation works exactly when an ordinary expression can bring a fresh variable `v` in `F v` to the head. This family has the degree of halting. [Proof](research/claims/C061.md) · [Lean sufficiency](weak/Filtered.lean#L221-L227)

[Theorem 17.8](four/four.pdf#page=33) allows several slots, each with a separate instruction and a filter of all the old values. Draw an arrow when one slot can pass a value to another. A directed cycle is necessary and sufficient. Even two slots that only pass data to each other can generate. [Paper proof](research/claims/C063.md) · [Example](experiments/records/E063.md)

[The unary problem reduces to the immediate one](four/four.pdf#page=7). The [remaining comparison](four/four.pdf#page=8) uses rules `Z → a | B` with a fixed to K, S or I. [Requiring complete erasure fails](four/four.pdf#page=10).

**Why the test misses generators.** One program can store a target as its argument without ever returning it. The other discards every input. This [single example](four/four.pdf#page=22) works for both switches and fails the two-path test. [Lean proof](weak/Register.lean#L202-L223) · [Replay](results/register.log)

Every generator must pass a [different finite test](four/four.pdf#page=27). [Passing it leaves a problem at least as hard as halting](four/four.pdf#page=25), even with infinitely many distinct states that reset on one more input.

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
python3 -B experiments/check_letters.py
python3 -B experiments/check_spines.py
python3 -B experiments/check_register.py
python3 -B experiments/check_filter.py
python3 -B experiments/check_depth.py
python3 -B experiments/check_graph.py
python3 -B experiments/check_live.py
python3 -B experiments/check_live_clock.py
python3 -B experiments/check_tree_tests.py
python3 -B experiments/check_commands.py
python3 -B experiments/check_readings.py
papers/build.sh
```

[Exact problem](research/problem.md) · [Results and limits](STATE.md) · [Claim index](research/INDEX.md) · [Sources](sources/README.md) · [Reviews](reviews/four.md) · [Kernel replay](results/sparse.log) · [Contributing](CONTRIBUTING.md)
