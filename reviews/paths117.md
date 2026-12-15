# Numerical certificates for the two switch problems

[Issue 117](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/117) · [Plan](../research/approaches/A117.md) · [Proof revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/38c42ed4df168702720c5fe8e29df15cf845957e) · [Prior release](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/99d88a839eaf3be29bc2a97cc298144c55919ab1)

## What is checked

- [Full successor list](../weak/TerminalPaths.lean#L11-L107). The checker uses the [original one-step relation](../weak/Choice.lean#L8-L21) for an arbitrary finite table. It tests an exact saturated root at each position, including extra arguments by descent. It does not treat a stuck head as a normal tree.
- [Path equivalence](../weak/TerminalPaths.lean#L109-L134). Each natural in the list is a zero-based index for the current term. A successful replay gives a finite forward path. Induction on an arbitrary path supplies a list. Empty lists leave the source unchanged.
- [Codes](../weak/TerminalSyntax.lean#L8-L124). Lists of natural numbers have a two-sided inverse. The term, pattern and candidate decoders are total and give the original objects on their codes. They need not be injective. Names are natural numbers. The two application tags distinguish an application inside a fixed term from an application of patterns. A failed stack operation clears the stack and scanning continues.
- [Different roles](../weak/TerminalNumbers.lean#L10-L49). Source and fixed trees allow free names. The target must be [closed](../weak/TerminalUpper.lean#L11-L21) but can contain Z. The ordinary switch program must be closed with no Z. Both restricted decoders default to K on trees failing their respective tests. Canonical program codes are exactly those which encode back to the same number.
- [Testing](../weak/TerminalUpper.lean#L23-L74) compares the actual endpoint with one simultaneous filling of every hole. The supplied-pair predicate checks the reduction property alone. Check legality separately or use `accept`. A fixed term without holes cannot be used as an existence witness. The proof [converting a bare hole](../weak/TerminalUpper.lean#L76-L93) keeps the source. It asks for the target K t itself.
- [Numerical formulas](../weak/TerminalNumbers.lean#L51-L92). False selects the nullary rule, true the unary rule. In the count parameter, none permits any positive count and some k requires k+1. The fixed source can be arbitrary. For existence the same candidate number works for all target numbers. Only the path number may depend on the target.
- [Composition with the normal family](../weak/TerminalNumbers.lean#L95-L143) puts the explicit numerical tests on the right of both lower-bound equivalences for every supplied expression. The fixed pair is legal. For the fixed-pair reduction we use the row-zero expression. For one universal expression use the restriction in [C116](../research/claims/C116.md).
- [Kernel controls](../weak/TerminalPathControls.lean) choose different alternatives after duplication, erase a pending copy, keep an open argument, reject a missing step, and check the literal result of a zero-step path. The small numerical examples concern a single target and a single certificate.

**Boundary.** The Boolean functions are executable finite algorithms. The arguments that these operations are computable, that a universal primitive recursive predicate suffices, and that the formulas give the stated arithmetic levels and Turing degrees are ordinary mathematics. A type such as `Nat → Bool` alone would give no such evidence. No finite search is used to assert failure of generation.

## Clean replay, 15 December 2026

**PASS** from a fresh public clone at `38c42ed4df168702720c5fe8e29df15cf845957e` with no build or library directory. Ran `./weak/verify-terminal.sh` with Git, Python 3.12.5, Lake, Lean 4.36.0 (macOS arm64, one thread), leanexport, leanchecker and Nanoda. The script fetched [Peng’s pinned library](https://github.com/Galuisss/double-fixed-points-and-uniform-universal-generators/tree/075d307f1acc50eb6585c66221867a56ddab7cd6). Both kernels accepted 3,684 declarations. The tracked checkout remained clean.

A second inventory check found all [164 roots](../weak/TerminalAudit.lean), the exact same [150 upstream names](../weak/terminal-names.txt), and no loss of public theorem dependencies compared with the prior export. The earlier 119 lists in the [axiom inventory](../weak/terminal-axioms.txt) are byte-identical. The four standalone upper theorems use propext and Quot.sound. The four compositions with the previous reductions also use Classical.choice. No other axioms occur.

| File | SHA-256 |
| --- | --- |
| [Fresh replay log](../results/terminal-paths.log) | `b768a8515428f8bbf5b58ac32e697af5aeaab85c6a9ab90b8da5059d664f4a49` |
| Incremental and clean export | `4e2d535c7cac7d0923be4c458317a1998505aa5e5520a133965ec88e5db544ca` |

The [read-only workflow](../.github/workflows/weak.yml) previously invoked only the 794-root broad script. A local YAML comparison against the base found exactly two changes. An edit to the focused script now triggers the job. The job runs the focused script after the broad one. The runner, permissions, timeout, pinned checkout and pinned toolchain are unchanged. The two scripts use different export directories. A pass of the separate Lean 4.33.1 infrastructure smoke test is not evidence about either mathematical audit.

## Run the numerical example

**PASS** on the clean proof revision. After `./weak/verify-terminal.sh`, run from the root in a fresh shell with Lean 4.36.0 on PATH.

```sh
cd weak
export LEAN_PATH="$PWD/build/terminal:$PWD/source/.lake/build/lib/lean"
lean --stdin <<'LEAN'
import TerminalPathControls
open Terminal.Cert
#eval [false, true].map fun a =>
  (findPair a (some 1) 16 5398592 64 0, findPair a (some 1) 16 674880 64 0)
#eval (unpack 69, unpack 13)
open Terminal.Cert.Controls
example : replay imm z [2] = none := by rfl
#eval ((Terminal.Cert.next imm z).length, (replay imm z [2]).isNone)
LEAN
```

The results are `[(true, false), (true, false)]`, `([0, 1, 3], [0, 1, 0])` and `(2, true)`. In [Example 47.3](../four/four.pdf#page=156) the program is S, the target is Z, and the pattern consists of two holes. The empty path works from Z Z. It fails from Z K. The separate lists with three indices distinguish making a second choice from erasing the other copy. The last computation checks that bare Z has two immediate choices and that index 2 is invalid. The inline Lean example proves that replay returns none by definitional equality. It is a separate smoke check outside the exported roots. These evaluations illustrate the [proved controls](../weak/TerminalPathControls.lean#L39-L89).

## Relation to the other replays

The [broad weak check](pattern113.md#clean-replay-on-15-december-2026) uses 794 roots, 193 WeakCL names and 6,220 declarations. Its source modules, scripts, inventories and replay configuration are unchanged since [91b7883](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/91b7883af0b23aacb2d9e71887ac8f1bd5e1b5eb). The broad script and its imported files do not load the Terminal modules. [The lambda check](gates109.md#clean-replay-for-the-full-article-15-december-2026) uses three roots, 1,745 declarations and only propext and Quot.sound. The entire lambda directory is unchanged since [b45df46](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/b45df4668e49db6d8fc56fd6acc26ad15b7e1cae). We compared the current sources against both clean local replays from 15 December. The exports overlap and their sizes should not be added.

A direct inventory of the three exports confirmed the original weak and lambda theorem names and the numerical formulas above. The broad export contains no theorem in the Terminal namespace.

| Audit | Clean clone | Lean roots | Declarations | Export SHA-256 |
| --- | --- | ---: | ---: | --- |
| [Switch](../weak/verify-terminal.sh) | [38c42ed](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/38c42ed4df168702720c5fe8e29df15cf845957e) | 164 | 3,684 | `4e2d535c7cac7d0923be4c458317a1998505aa5e5520a133965ec88e5db544ca` |
| [Weak](../weak/verify.sh) | [91b7883](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/91b7883af0b23aacb2d9e71887ac8f1bd5e1b5eb) | 794 | 6,220 | `53aca2aa417c063836215cc518cb7fddf825b54f41506bdde5bdd0534fb6f184` |
| [Lambda](../lambda/verify.sh) | [b45df46](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/b45df4668e49db6d8fc56fd6acc26ad15b7e1cae) | 3 | 1,745 | `13bc675809946a44cfa286fb2ce663fed5684c3d67930bc5a1101969f9426c00` |

The broad and lambda results concern Peng’s original questions and earlier extensions. The new numerical results concern added switches. The question whether the two switches agree for every individual input remains separate.

## Independent readings, 15 December 2026

**Formal review, PASS** on [38c42ed](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/38c42ed4df168702720c5fe8e29df15cf845957e). A separate read-only Codex reader compared the five new modules with the definitions of reduction, arity, slot order, repeated filling and literal endpoints. The reader confirmed the two implication directions, testing of nonclosed candidates, the source-preserving properness argument, the single numerical witness outside the target quantifier and the composition with [the normal input](../weak/TerminalNormalMatrix.lean#L60-L103). No semantic counterexample was found. This was a source review. The kernel checks were separate.

The reader initially noted an apparently absent out-of-range example and the old root count in the draft guide. On rechecking, the reader confirmed that [index 2 on bare Z](../weak/TerminalPathControls.lean#L19-L25) is out of range and already rejected. The Boolean alone would not distinguish a missing entry from a wrong endpoint. The additional diagnostic above checks the stronger equality to none directly. The reader confirmed that the [guide](../weak/README.md#restricted-ski-switches) now gives 164 current roots and identifies the earlier 119-root log.

**Paper review, PASS after clarification.** A fresh Codex reader reconstructed [§47](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/d1bbb124aac009f615b55cdf424e033ce9c292e1/four/four.tex#L12251-L12422) from the problem and paper before seeing Lean or any earlier review. The reader checked the arbitrary path induction and the distinction between a target number and a column of the lower reduction. They verified the two lists, the worked numbers in §§44, 45 and 47 and the literal zero-step example. They used the earlier theorems as stated for the lower bounds.

The reader requested a clearer distinction between fixed trees and pairs of patterns, between the test of a supplied pair and the proper-root requirement for existence, and between exact arity at the root and extra operands above a redex. The [revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/a4fa8a7fc0b047d5d87d47749f1718afcc085530) spells these out. It also specifies the application-tree scope and points to §42 for hardness. The same reader confirmed that these clarifications and the final line edits resolve every concern at LaTeX SHA-256 `c83a3ae841e40425d243cfa2f615665f8dc4c9e785ea76cc4ae5614e06d4b7a8`.
