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
