# Review of the two-command reduction

14 December 2026 · [Issue 109](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/109) · [Question 28](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/28) · [C109](../research/claims/C109.md) · [Proof](../notes/2026-12-14-gates-terminal.md).

The first claim used 388b79ddc7cb988ad5b3d44c1c12816d7c1307d9. The formalization and final investigation were based on 20e2ba3238304487cb1e5cd9bd52b51340428c8f on the same local branch. Main was af08a34a2eb6ed0832f3c367c46f70b5b1f9fad5. No argument depends on the paused work in issues 102 or 103.

## Readback

* [Choice.Admits](../weak/Choice.lean) quantifies the source and a positive pattern before the target. The fixed parts may be open. The Boolean specifies whether exactly one occurrence is required. [Signal.Exactly](../weak/RowResult.lean) and [Once.Produces](../weak/PlugOnce.lean) give the count and fixed-pair versions. These definitions require paths to literal trees.
* [The nullary table](../weak/InertTable.lean) represents Z by variable zero and free parameters by successor indices on the negative side. The inserted alternatives are closed ordinary trees. The positive construction uses put on the actual SKIZ terms and put_view on closed targets. [The applied table](../weak/UnaryChoice.lean) takes one argument. Its inclusion is only used from applied success to immediate success. The positive proof supplies an argument at every choice.
* [TerminalRows](../weak/TerminalRows.lean) takes an inverse coding of triples and a decidable ternary predicate, with the instance parameter already fixed. The invalid-code case gives at most one extra preimage. [TerminalMachine](../weak/TerminalMachine.lean) uses the instruction set and digit alphabet of [Machine](../weak/Machine.lean). Returns records a finite run with the right stack as output. Halting imposes no restriction on the left stack. Realizes requires a run for every unary input, returning exactly the requested unary output. The SKI compiler, folds and the stream traversal by genuine ordinary reductions are checked. There is no assumption about the order in which a competing system will run a machine.
* [Terminal.negative](../weak/TerminalResult.lean) needs just a machine for a total function with finite fibres. It uses no closedness, response, schedule or erasure assumption on alleged witnesses and no column machine. [Terminal.rare](../weak/TerminalMonitor.lean) treats **every** command word. Different suffix lengths would force a partial S command to meet a normal payload. This is the point where mere analysis of the successful words would have been insufficient.
* [Terminal.factor and commute](../weak/TerminalFactor.lean) handle unresolved choices and duplication by disjoint rounds. The square is between ordinary and mixed paths. A square between two competing choices would be false. [Terminal.length_bound](../weak/TerminalExtract.lean) joins only the two ordinary paths from the shared observation. The second child bracket protects the pure state. Appending I reduces zero-input extraction to the same address. The partial S shape separately rules out K and Kⁿ S.
* [Terminal.segment](../weak/TerminalCall.lean) checks every possible interruption. [Terminal.simulation](../weak/TerminalSimulation.lean) proves the hypothesis used by the descent, by induction on remaining head steps. At step zero the specified head segment can stop before the next contraction. Once c has taken the head, even on the very last step, the call is complete. A completed call uses reset on the projected side. A premature split can use a new source for its expanded template.
* [Terminal.exits](../weak/TerminalExit.lean) uses the repository's Interval.Exit, a join to a bounded pool with a bounded route from the pool side. This suffices for the proof. The stronger finite set of literal exits in §5 is an ordinary argument. The marker prefix K K is counted as a fixed tree separately from K and Kⁿ S. [TerminalDescent](../weak/TerminalDescent.lean) uses [Interval.Whole.root](../weak/SpineSource.lean) at depth zero before a call and again after a split. The second exit is available because the expanded decoration still reaches the fixed collapsed observation. There is no accumulation of source bounds along a sequence of completed calls.
* [Equivalences](../weak/TerminalResult.lean) take A realizing the coded value and J realizing the column. [Witnesses](../weak/TerminalCandidate.lean) use J in the source and the fixed part. Only A occurs as a machine parameter in M. The hole count is k+1. Fixing the row to zero for the Π⁰₂ problem is sound because **every other row is disabled**. Arbitrary instances with a different successful row are not the inputs of that reduction.

Neither kernel proves the general hierarchy facts, the coding of finite inputs by natural numbers, the existence and effective selection of the specified two-stack programs, or the computability of the resulting many-one reductions. See §§1 and 8 for these ordinary arguments. The other Π⁰₂ reduction that fixes M is [C104](../research/claims/C104.md). Its two ordinary position lemmas have separate audit roots.

## Checks and revisions

The independent readers were separate Codex agents. No human review or priority is claimed.

1. Two readers passed the first complete ordinary draft, SHA-256 `ab4b9958c8eeaa83e207aee5fb6119a096a0f3b307fe9f2b74a6db1b2b102d57`. It used a coloured development square, C106 §1 for the selectors and K I (Kⁿ I) as marker. They checked the incomparable successful words, the final operand after the first S and the use of the same entering bound for every new pair of inputs. They requested a separate name for the marker and explicit quantifiers.
2. The revised argument uses ordinary commutation, starts the first record at M K, projects an unchosen Z to M (K I) and uses the existing marker K K (Kⁿ S). It removes the dependency on C106. A fresh reader passed the entire ordinary proof at `6497079105b667adc726b850572634a011f2fb70ba2868fd6d2de33a7e7cf5c3`. The opening now limits the bounded observation claim to a record with zero or one operand. A completed call could erase either child. The text clarifies how e enters every state via the seed.
3. Two further independent readers passed the negative and positive Lean interfaces and their dependencies respectively. The initial combined hash of the eighteen modules was `974310584bbf0ce74d3fcc77d39b390fdeaa9b41f0340404ec9a149e086e0e3c`. The readback caught imprecise comments about where the decoder occurs and distinguished Interval.Exit from a finite set of literal exits. Only comments in TerminalMachine and TerminalResult changed. With files concatenated in C locale name order the resulting hash is `9a336bddacc109d54e3a90173aa69ad506314d93981cac25dde844eb8bd0bc75`. The final note has SHA-256 `1b19fb4f3c13cde188dbedb5b0eb0739c42ce1783b6e5c977efdf694b19b2370`.

The older bounds in C028 remain true. The dependents A038 and A039 concern a negative instance and finite tests, respectively. Their definitions and conclusions remain valid. The C033 multiplicities and the C041–C042 comparisons use the same predicates. The original paper and earlier ledger entries give historical statements. A105–A108 are independent of the new lower bound. The distinction between the full degree and the short eraser promise in C107 is essential.

## External comparison

Rechecked [the original TLCA problem](https://tlca.di.unito.it/opltlca/problem10.pdf) and [Peng's v1](https://hexagonmath.org/pdf/2612.01327v1#page=2). A direct fetch matched the [recorded hash](../sources/README.md) `990d1f7bac5f591527524ddb4b091c4d9400158a80b9d50ddc94edefc63ff281`. Theorem 1.3 concerns the ordinary weak bases and the lambda cases. The new argument draws on the projection and marker methods of §8 through the local development. Upstream HEAD was still [075d307f1acc50eb6585c66221867a56ddab7cd6](https://github.com/Galuisss/double-fixed-points-and-uniform-universal-generators/tree/075d307f1acc50eb6585c66221867a56ddab7cd6). Searches combining uniform universal generators, SKI, Peng, Statman, complexity, four symbols and competing rules did not identify another treatment of the two exact switch degrees. New work is incompletely indexed. We used [Marks, §§16.7–16.10](https://math.berkeley.edu/~marks/notes/computability_notes_v1.pdf#page=68) for hierarchy facts and checked the tape simulation against [Cornell, p. 12](https://www.cs.cornell.edu/courses/cs4820/2025fa/handouts/turingm.pdf#page=12). The latter has a separate input head. Our unary input begins on a stack.

## Replay

Run from the repository root with Lean 4.36.0, Git and Python 3.12.

```sh
./weak/verify-terminal.sh
python3 -B scripts/research.py check
python3 -B scripts/check.py --experiments
```

The [script](../weak/verify-terminal.sh) builds the local dependency closure on one Lean thread at the pinned upstream revision. The [audit](../weak/TerminalAudit.lean) checks 27 roots for C109 and two for C104. The export has exactly the three axioms propext, Classical.choice and Quot.sound. We checked the one extra upstream name beyond the previous inventory, WeakCL.normal_K, proved by cases on a purported step at K in [Syntax.lean](https://github.com/Galuisss/double-fixed-points-and-uniform-universal-generators/blob/075d307f1acc50eb6585c66221867a56ddab7cd6/WeakCL/Syntax.lean#L140). [Output](../results/terminal.log) includes the Lean kernel and Nanoda replay. These focused checks leave the existing 794-root audit unchanged. The finite fixtures in [E109](../experiments/records/E109.md) exercise short words and literal paths independently. They do not infer any universal statement from a cutoff.

## Committed verification

Local revision `dae086e0f4e03ffe9a9e52bcd7c7755e4c78b772`, 14 December 2026, arm64 macOS. The earlier complete check was repeated after the two comments were clarified. Two clean procedures were run in sequence with existing installed runtimes.

* **PASS** for `python3 -B scripts/reproduce.py --output <fresh-directory>` from a clean committed checkout. The output directory is outside the checkout being checked. Python 3.12.4 passed 41 tests and all 16 registered experiments. The E109 output matched [the saved log](../results/gates109.log) byte for byte.
* **PASS** for the separate `./weak/verify-terminal.sh` on the same revision starting without weak/source or weak/build. The script checked out the pinned upstream, compiled with warnings as errors and one Lean thread and exported the transitive dependencies of all 29 roots. Lean 4.36.0 and Nanoda accepted the export, with 3,035 declarations reported by Nanoda. The output matched [the saved log](../results/terminal.log) byte for byte, SHA-256 `94dac6c300215000ae767993ae516978944f629721e51f9c53ab7474dbc3289d`. No holes or project axioms were added.
* **NOT RUN** for the unrelated optional infrastructure smoke proof (the formal field of the Python receipt), the larger historical audit, and manuscript builds. The check above is the dedicated proof audit. No manuscript was edited.

The next question is the same-input comparison in [C109](../research/claims/C109.md). It remains open.

## Clean replay for the full article, 15 December 2026

[Issue 112](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/112) · [Source revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/b45df4668e49db6d8fc56fd6acc26ad15b7e1cae) · [Execution refactor](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/82c5c7681dc76c3310ba939cfd0fc1f894c1a842)

Started from a clean public clone without upstream sources or compiled objects. Both upstream checkouts used revision `075d307f1acc50eb6585c66221867a56ddab7cd6`. Used Lean 4.36.0, macOS arm64 and Python 3.12.5. Ran the three proof checks in sequence, using one Lean thread. For the latter two the only change in the executed shell text was setting `LEAN_NUM_THREADS=1` in place of 2. The working tree stayed clean. Each proof check compiled with warnings fatal. Lean's default kernel and Nanoda independently accepted each export.

| Check | Roots | WeakCL names | Nanoda declarations | Exact axiom union |
| --- | ---: | ---: | ---: | --- |
| [Terminal reduction](../weak/verify-terminal.sh) | 29 | 150 | 3,042 | propext, Classical.choice, Quot.sound |
| [Weak and extension proofs](../weak/verify.sh) | 794 | 193 | 6,219 | propext, Classical.choice, Quot.sound |
| [Lambda witness](../lambda/verify.sh) | 3 | — | 1,745 | propext, Quot.sound |

The exports overlap. The 29 roots include two right-slot results. The 794-root check is separate. A second read of all three JSON exports confirmed the exact axiom sets and the presence of the four terminal equivalences, `RankProof.noSK`, `RankProof.noSKI`, `Branch.sharedStage`, `Branch.cycle` and `Branch.both` in their respective exports. The lambda witness uses Peng's syntax and library. Peng retains priority for all three original answers. The reduction in [C109](../research/claims/C109.md) concerns the two added switch rules only.

The focused log differs from [the archived run](../results/terminal.log) only in its final declaration count, 3,042 in place of 3,035. This agrees with [issue 111](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/111). Between the archived proof and this replay the shared execution layer and its consumers changed. No terminal theorem or axiom list changed. The archived record stays tied to its own revision.

| Local evidence | SHA-256 of this run |
| --- | --- |
| Focused standard output | `3b24bf8bc84b4e565d1daa69ce0e4a5afe252a4f338e339d14a27b440ff70f1c` |
| Focused export | `eb4934d9f9741fe492977e3e53c8b3c40d70c568a489252eb1a25c4689c25328` |
| Full weak export | `f2d5c4baf5bed0aacb5a8f69a61711a750e7bc0eeb752f21b46a66baae92246c` |
| Lambda export | `13bc675809946a44cfa286fb2ce663fed5684c3d67930bc5a1101969f9426c00` |

To reproduce from the root with the pinned toolchains and the [export tools](../weak/README.md), run `./weak/verify-terminal.sh`, `./weak/verify.sh` and `./lambda/verify.sh`. These checks establish the audited implications from the stated hypotheses. The compiler input tables and the computability-theoretic interpretation still require the paper proof.
