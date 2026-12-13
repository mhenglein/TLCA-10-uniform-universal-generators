# Plan

1. A001 tests whether direct branching preserves the exact syntax of each target, the single initial redex and the return property. Check by induction on the target SK tree, then replay the Lean proof.
2. A002 seeks a shorter proof of the weak combinatory obstruction. Start with a family of erased markers. Try to preserve their order under a single reduction and compose the comparisons. Test copying, erasing and arguments never consumed. Success requires a proof for every fixed context. If the proof still uses Peng's lemmas, report precisely which parts were simplified.
