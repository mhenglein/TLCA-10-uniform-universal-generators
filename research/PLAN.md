# Plan

1. A001 tests whether direct branching preserves the exact syntax of each target, the single initial redex and the return property. Check by induction on the target SK tree, then replay the Lean proof.
2. A002 seeks a shorter proof of the weak combinatory obstruction. Start with a family of erased markers. Try to preserve their order under a single reduction and compose the comparisons. Test copying, erasing and arguments never consumed. Success requires a proof for every fixed context. If the proof still uses Peng's lemmas, report precisely which parts were simplified.
3. A003 checks an abstract order theorem. Use one common high subsequence and allow an arbitrary cost for the actual path. Test a constant word, an unbounded shift and an empty endpoint.
4. Issue 4 connects the order theorem to weak reduction. Audit the dependency graph to exclude use of Peng's negative theorem or its counting argument.
5. A005 reconstructs the proof on paper. Check a fresh reading, a separate Lean comparison, links, PDF rendering and the exact result credited to Peng.
6. A006 bounds arbitrary factors in a reduction interval. Lift the rank that detects failure to join a finite pool cheaply. Follow the function to the first step crossing a cut. Compare controlled sources with Peng's Theorem 8.2.
7. A007 tests the exit assumption with a closed SK loop and a surrounding eraser. Check both pairwise joins and the absence of a common reduct.
8. A008 simulates mutually recursive head rules by diagonal application in SKI. Preserve partial applications with tags. Test a definable K, a system without K and a positive generator.
9. A009 assembles a companion paper. Have a fresh reader reconstruct the implications. Check proof dependencies, examples, PDF, links and the integrated release.
10. A010 combines the independent ground and head arguments into an exact test. Check nontrivial one-hole contexts, repeated holes, open sources and the empty case.
11. A011 tests whether two different head behaviours already obstruct universal generation, even without erasing rules. Prove stability before using the extra deletion.
12. A012 follows deterministic walks of nullary symbols until the first application and tests whether a unary exception is possible.
13. A013 projects reachable terms to finitely many head states whenever a required instance reaches idle. Use left combs to force unbounded width.
14. A014 reconstructs the classification in ordinary mathematics. Review the paper from the original statement and independently audit Lean, its dependencies, controls and clean replay.
