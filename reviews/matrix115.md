# Direct compilation of the arithmetic matrix

[Issue 115](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/115) · [Plan](../research/approaches/A115.md) · [Compiler](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/9f1b74b3464e376b6c900100e9037172684a9ad7) · [Reduction](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/9d0b4ba86ff7381bcf19ae96f14c599efd55ea7c) · [Previous scope](column114.md)

## Exact scope

The [syntax](../weak/TerminalPrimitive.lean) contains zero, successor, projection, finite composition and primitive recursion. The argument tuple uses slot zero last. The child family of a composition with k operands is a function on Fin k, so listing its k values gives a finite expression. The [compiler](../weak/TerminalPrimitiveSKI.lean#L76-L136) and [bounded tests](../weak/TerminalBounded.lean#L59-L143) are total definitions on that syntax. The program evaluating them is ordinary closed weak SKI. The proof uses a chosen path of forward contractions. It makes no claim that every evaluation order terminates.

[The value computation](../weak/TerminalEvaluator.lean#L48-L69) uses the concrete projections of C114. It takes no machine specification. [Assembly](../weak/TerminalMatrix.lean#L14-L57) stores the computation in the live branch, retains the fixed source and bundles the target before requesting it. The converse uses the [generalized local estimate](../weak/TerminalReadout.lean#L102-L130) with no supplied column reader. The arbitrary competing source or pattern may be open. The [five public conclusions](../weak/TerminalMatrix.lean#L137-L171) cover both arities, unrestricted and one-hole existence, every prescribed positive count, the fixed source, testing a fixed pair and reading a productive row.

[Controls](../weak/TerminalMatrixControls.lean) exercise an all-true predicate, an all-false predicate, the literal Z in two positions, failure at column one after success at zero, and a productive nonzero row while row zero fails. One fixed pair works precisely at parameter zero. For the predicate s > 0, the codes 3, 19, 35 have bounds zero, one and two in row 2, column 0. The literal results after folding are respectively the payloads for 3, 2 and 35. In particular the last rejection depends on minimality.

[Arithmetic normal form](../sources/README.md#a-direct-evaluator-for-the-arithmetic-predicate-15-december-2026), the arithmetical hierarchy, the effectiveness of a syntax encoding as a numerical map, and the upper bounds by enumeration of finite paths are paper arguments. There is no Lean assumption postulating an evaluator for the predicate or a machine implementing a chosen predicate. The compiler takes a finite expression. It does not take an arbitrary total function.

## Fresh verification on 15 December 2026

Starting from a clean public clone of `9d0b4ba86ff7381bcf19ae96f14c599efd55ea7c` with neither compiled outputs nor a local copy of the upstream sources, run `./weak/verify-terminal.sh`. We used macOS arm64, Git, Python 3.12.5, Lean 4.36.0 with one thread, Lake, leanexport, leanchecker and Nanoda. The script fetched [Peng's pinned library](https://github.com/Galuisss/double-fixed-points-and-uniform-universal-generators/tree/075d307f1acc50eb6585c66221867a56ddab7cd6). No tracked changes occurred.

**PASS** in the default Lean kernel and Nanoda for 3,333 declarations. A separate inventory comparison checked all [86 roots](../weak/TerminalAudit.lean) against the export, the [150 upstream names](../weak/terminal-names.txt) and the exact [per-root lists](../weak/terminal-axioms.txt). Every earlier public theorem dependency is present. The earlier 54 lists agree exactly. The 15 new arithmetic and compiler checks use propext alone or propext and Quot.sound. The new controller implications also use Classical.choice. There are no additional axioms.

| File | SHA-256 |
| --- | --- |
| [Clean output](../results/terminal-matrix.log) | `bd033d0edf81ea63220f7353582b73720a8c1bbd7dd7cd36e96389557d92f806` |
| Incremental and clean export | `1e2e16ac6ba88cb385479491651c01a4c347cf10da8401ad7378a9d9a0ae0f3a` |

The initial compiler-only checkpoint exported 69 roots. The complete proof extends it. The earlier 794-root weak script and lambda audit do not import any changed modules. The repository's optional 4.33.1 infrastructure check is separate.

## Independent readings, 15 December 2026

These were separate read-only Codex reviews. The readers did not run the kernel checks.

- **Compiler review, PASS with two earlier gaps.** At [the compiler checkpoint](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/9f1b74b3464e376b6c900100e9037172684a9ad7) the evaluator computed the right value but the machine-specific interface did not consume it. The row-zero test had yet to be connected. At [the reduction checkpoint](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/9d0b4ba86ff7381bcf19ae96f14c599efd55ea7c) the same reader confirmed that `pattern_row_of` takes a direct computation, `assemble` supplies it and `rowZeroTest` proves the prescribed test. The remaining step from a general decidable predicate to primitive recursive syntax is explicitly mathematical.
- **Independent Lean interface review, PASS.** At the reduction checkpoint a second reader traced the input coordinates, bounded tests, stack, productive-row witnesses, legal fixed source, multiplicities, unrestricted recovery and controls. In particular the inert variable of the internal decoder is sent to the fourth letter by `put`. The result concerns weak SKI extended with the specified switch. The compiler establishes a particular forward path.
- **Independent paper reading, PASS.** Using the statement and the manuscript before any Lean, another reader reconstructed the least-bound calculation, the infinite-preimage criterion, the literal target path for each switch and the recovery argument, including the open cases. The reader accepted the use of Kleene’s theorem for the two lower bounds and asked for clearer separation of the fixed source and varying M, the test function and the procedure number, and the inputs and computation record. [The revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/211dfbdab1b5543db1cdc7f05e2249a05aab7e43) spells out all three distinctions. The reader rechecked the diff and reported no remaining concern.

No unresolved objection to C115. See [publication checks](publication.md#direct-arithmetic-compiler-15-december-2026).
