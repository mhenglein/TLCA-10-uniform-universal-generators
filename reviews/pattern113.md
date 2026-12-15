# Local extraction and pattern size

[Issue 113](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/113) · [Plan](../research/approaches/A113.md) · [Proof revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/91b7883af0b23aacb2d9e71887ac8f1bd5e1b5eb) · [Preceding audit](gates109.md#clean-replay-for-the-full-article-15-december-2026)

## Clean replay on 15 December 2026

Cloned the public branch at `91b7883af0b23aacb2d9e71887ac8f1bd5e1b5eb` into an empty directory. It contained neither upstream sources nor compiled objects. The two checks used Lean 4.36.0, Python 3.12.5, macOS arm64 and [Peng's library](https://github.com/Galuisss/double-fixed-points-and-uniform-universal-generators/tree/075d307f1acc50eb6585c66221867a56ddab7cd6) at `075d307f1acc50eb6585c66221867a56ddab7cd6`. The scripts require Git, Lake, leanexport, leanchecker and Nanoda on PATH. From the root, run the following in sequence.

```sh
./weak/verify-terminal.sh
./weak/verify.sh
```

The first command uses one Lean thread. For the second we ran the same script with its thread count changed from two to one in memory to limit local resource usage. The second run compiled the local modules again into its own output directory. Both scripts treated warnings as errors, checked the upstream checkout and replayed the exports in the Lean kernel and Nanoda. The Git worktree remained clean.

| Check | Roots | WeakCL names | Declarations replayed | Result |
| --- | ---: | ---: | ---: | --- |
| [Switch reduction and readout](../results/terminal-pattern.log) | 42 | 150 | 3,073 | PASS |
| [Weak and earlier extension audit](../weak/verify.sh) | 794 | 193 | 6,220 | PASS |

The exports overlap. Each has exactly `propext`, `Classical.choice` and `Quot.sound` in its axiom union. The [42 lists](../weak/terminal-axioms.txt) give the exact dependencies by theorem. For example [uniqueness](../weak/TerminalReadout.lean#L18-L21) uses only `propext`. The [script](../weak/verify-terminal.sh) compares those lists and the [complete upstream inventory](../weak/terminal-names.txt). The first 29 lists match [the archived audit](../results/terminal.log). All 150 upstream names match the [previous base](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/9d03c07cd3c065c062e476be106f885dea236d86) exactly. The second audit still checks its own full inventory. The lambda proof has no dependency on these changed files. Its [three-root replay](gates109.md#clean-replay-for-the-full-article-15-december-2026) applies unchanged.

### Export comparison

Reparsed both exports independently. The incremental and clean switch exports matched byte for byte. We checked the presence of all 42 focused roots, and of `RankProof.noSK`, `RankProof.noSKI` and both marker lemmas in the wider export. No new upstream names or axioms appeared.

A first comparison expected every earlier theorem name to remain in each export. It flagged [oneMarker](../weak/InertTable.lean#L167-L170) in the focused export. This proof now uses the stronger [oneMarkerAtK](../weak/InertTable.lean#L149-L165) directly. It gives the extra equality needed to track the exact tree C[K]. The old lemma remains available with the same statement and is checked in the 794-root export. The latter retains all previous public theorem names and gains exactly one, `Presentation.Choice.Four.oneMarkerAtK`. This accounts for the change from 6,219 to 6,220 declarations.

| File in the local replay | SHA-256 |
| --- | --- |
| [Focused standard output](../results/terminal-pattern.log) | `211223e97f6e3d6fd4406533cb02cb7623ec109391654608068b07d82366af88` |
| Focused export | `e1db20273319c596baf1d3ae353a7af447ac816aeabaaa3266cd0ab0485266e8` |
| Full weak export | `53aca2aa417c063836215cc518cb7fddf825b54f41506bdde5bdd0534fb6f184` |

## Scope

* The [tree comparison](../weak/TerminalExtract.lean#L93-L107) permits two different plans. Only paths under ordinary reduction are joined. The right child of the one-input bracket gives a common protected address. Purity keeps choices out of the stored value. The [suffix calculation](../weak/TerminalMonitor.lean#L169-L182) forces the same value and equal suffix lengths.
* The [local estimate](../weak/TerminalDescent.lean#L110-L139) needs bounded observations only on the literal collapsed pattern. The [extraction](../weak/TerminalReadout.lean#L95-L124) assumes a machine that returns the given function on each unary input. No reader, source bound or global absence of productive rows is assumed. The statement on productive rows also uses the coding laws and a decidable predicate. The [occurrence of S](../weak/TerminalReadout.lean#L63-L76) holds for every plan without a machine output specification.
* The [positive lemma](../weak/TerminalResult.lean#L56-L66) needs coverage by the reader on one fibre. The [controls](../weak/TerminalControls.lean) instantiate two actual programs without machine hypotheses. Immediate halt rejects every pair as the value machine. Swapping then halting supplies zero for all inputs. Using the first machine as reader gives a successful literal one-hole pair for both switches. A fixed sibling can report any positive index on this example, even though only zero has infinite preimage. These are proofs with universal quantifiers over inputs and targets.
* Computability of the certificate enumeration, construction of the rank reader and universal predicate, the size envelope, the halting time reductions and all hierarchy statements are paper arguments.

## Independent formal reading

A separate Codex reader reviewed [the Lean revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/91b7883af0b23aacb2d9e71887ac8f1bd5e1b5eb) against the problem, the statement of [C109](../research/claims/C109.md), and [the new paper](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/213798148eb15c22b5501ecc2c01eb968b584dec/four/four.pdf#page=142) without relying on a build. The reader confirmed the order of quantifiers and literal forward paths, open sources, repeated and bare holes, arbitrary saved inputs, ordinary joins between different plans and the lack of a reader premise for extraction.

The reader checked the two sides of the local argument separately. The comparison can use arbitrary closed plans. The implication about productive rows uses the finite-fibre argument only at the reported row. No global failure hypothesis is needed. The reader confirmed that one can add an irrelevant report to an actual successful pattern and that every successful pattern in the compiled family contains a literal S. The claimed boundary between formal and ordinary arguments was accepted. No mathematical objection was raised.

The current script includes the historical 29 checks. The revised wording in §42 refers to that earlier record and directs readers to §43 for the 42-root command and evidence.

## Independent paper reading

A fresh Codex reader reconstructed the argument from the original problem and the article without entering Lean. The [review copy](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/213798148eb15c22b5501ecc2c01eb968b584dec/four/four.tex) had two weaknesses. Its proof cited the interruption estimate from §42 under a weaker hypothesis and did not give the address of the surviving state. The reader checked the coding, fixed-source construction, marker, multiplicities, halting times and size intervals. No counterexample to the degree statements was found.

The [revised proof](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/bbbefd98e30c40c853a3423fdf45dd96c69a7dc0/four/four.tex#L11322-L11466) proves [Lemma 43.2](../four/four.pdf#page=143) with a bound only on subtrees of the collapse. The source bound covers all saved inputs, including nested records. The next lemma gives the operand indices 2, 1, 2, 2, 1. Four partial S heads and a partial K protect the address along both the mixed path and the ordinary join. This avoids a confluence assumption on the switch.

**PASS after revision.** The same reader rechecked the text at SHA-256 `26c9c6e903dd4711dd33a19d59349908054873799a1a5b2718eb857fa29d9cd7` and confirmed both points were resolved. There was no remaining objection. The [publication check](publication.md#least-pattern-size-15-december-2026) compares the public source with its PDF. The review concerns this argument, without claiming priority for the original problem or deciding the pointwise comparison of the two switches.
