# Normal forms with a single varying chain

[Issue 116](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/116) · [Plan](../research/approaches/A116.md) · [Proof revision](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/d67ab1cae9e270753be8de90da0121a8e5e68c8d) · [Prior release](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/commit/431670bc60a7146e819d7db9341abf8c229d2cb1) · [Attribution](../sources/README.md#a-fixed-normal-input-context-15-december-2026)

## What changed

For any one [primitive recursive expression](../weak/TerminalPrimitive.lean) f, the input at e has the literal shape D[R(e)]. The [one-hole context](../weak/TerminalNormalMatrix.lean#L14-L27) depends on f alone. R(0) = K and R(e+1) = S R(e). The [decoder](../weak/TerminalNormalChain.lean#L25-L73) uses the pair construction credited to Bertram Felgenhauer by [John Tromp](https://tromp.github.io/blog/2021/11/05/sk-numerals). The [protection lemma](../weak/TerminalNormalShell.lean#L21-L61) establishes absence of a weak redex at every position. The [size proof](../weak/TerminalNormalSize.lean) gives 2(a+e)+1 nodes with a the number of applications at zero. This counts the input, independently of the size of the source or output pattern.

The [extended plan](../weak/TerminalProgram.lean#L30-L53) stores an actual selector with a forward path for every argument. The [fresh-variable certificate](../weak/TerminalNormalShell.lean#L9-L19) gives a finite test with a path witness. The original selector remains the default. [Literal identities and selection](../weak/TerminalNormalMatrix.lean#L39-L56) check the old term, the normal term, and both ordinary paths. Neither switched reachability nor failure is inferred from ordinary convertibility.

- [The initial raw call](../weak/TerminalRaw.lean#L112-L118) is the *unreduced* first selector application. Its reduction to the active branch licenses head projection. The forced prefix and the actual untouched child are recovered in [the head calculation](../weak/TerminalRaw.lean#L53-L87).
- [A choice at the head](../weak/TerminalSimulation.lean#L26-L48) is projected from the second application. The first choice uses an empty record, so only the projection needs a path to the reset. The second choice keeps the literal second application on both sides. A computation stopping early therefore needs no extra contractions on the target.
- The [reduction](../weak/TerminalNormalMatrix.lean#L60-L103) uses the existing [assembly theorem](../weak/TerminalMatrix.lean#L40-L57). Its local converse allows arbitrary open competing sources and patterns with a positive number of holes. [Controls](../weak/TerminalNormalControls.lean) cover zero, decoding two, both selectors, a literal double Z, failure, success with row zero unproductive, and a single fixed pair accepting just the first parameter.

**Formal boundary.** The normal input theorem is for every finite f. The fixed pair at row zero tests precisely that row when all productive rows must be zero. The proof also gives a direct reduction on an arbitrary three-argument q by changing f. To keep a *single* f for both reductions, choose it by classical computability theory and apply the former statement on the appropriate indices. The choice of f, injective parameter specialization, regular language argument, arithmetic hierarchy and size-bound consequences are on paper.

## Clean replay, 15 December 2026

**PASS** starting from a fresh public clone of `d67ab1cae9e270753be8de90da0121a8e5e68c8d` with neither build files nor a local library. Ran `./weak/verify-terminal.sh` with Git, Python 3.12.5, Lake, Lean 4.36.0 (one thread, macOS arm64), leanexport, leanchecker and Nanoda. The script fetched [Peng’s pinned library](https://github.com/Galuisss/double-fixed-points-and-uniform-universal-generators/tree/075d307f1acc50eb6585c66221867a56ddab7cd6). Both kernels checked 3,429 declarations. The tracked checkout stayed clean.

A second inventory pass compared all [119 theorem roots](../weak/TerminalAudit.lean), [axiom lists](../weak/terminal-axioms.txt) and [150 imported WeakCL names](../weak/terminal-names.txt). All earlier 86 lists are identical and every earlier public theorem dependency remains. The chain, shape, normality and size proofs use no axiom beyond propext. The controller results also use Classical.choice and Quot.sound. The 794-root weak audit and lambda audit do not import the changed modules. The optional Lean 4.33.1 smoke replay concerns the template infrastructure.

| File | SHA-256 |
| --- | --- |
| [Clean log](../results/terminal-normal.log) | `8f579deaddb7d3f5b288e0df8454cda6844755dde25ec8dcae5493f06c2d4968` |
| Incremental and clean export | `bcf4d1ee9144364a3f4e88979b3fc73d8ff59265369c34cd502d895365eda6ae` |
