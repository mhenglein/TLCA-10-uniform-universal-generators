# Plan

1. A001 tests whether direct branching preserves the exact syntax of each target, the single initial redex and the return property. Check by induction on the target SK tree, then replay the Lean proof.
2. A002 seeks a shorter proof of the weak combinatory obstruction. Start with a family of erased markers. Try to preserve their order under a single reduction and compose the comparisons. Test copying, erasing and arguments never consumed. Success requires a proof for every fixed context. If the proof still uses Peng's lemmas, report precisely which parts were simplified.
3. A003 checks an abstract order theorem. Use one common high subsequence and allow an arbitrary cost for the actual path. Test a constant word, an unbounded shift and an empty endpoint.
4. Issue 4 connects the order theorem to weak reduction. Audit the dependency graph to exclude use of Peng's negative theorem or its counting argument.
5. A005 reconstructs the proof on paper. Check a fresh reading, a separate Lean comparison, links, PDF rendering and the exact result credited to Peng.
