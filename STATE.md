# Research state

**Four symbols suffice when their rules can be chosen.** [C034](research/claims/C034.md) proves Σ⁰₃-completeness for one hole and for repeated holes. [Proof](packing/packing.pdf) · [Independent readings](reviews/four.md) · [326-root replay](results/response.log). [C036](research/claims/C036.md) formalizes the four-symbol compiler operations. The history and cost proof for this alphabet is on paper.

**The degrees of the restricted SKI switches remain open.** [C028](research/claims/C028.md) gives the precise scope. Both have a Σ⁰₁ lower bound and a Σ⁰₃ upper bound for existence. [Working paper](four/four.pdf) · [Degree question](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/28) · [Finite certificate counterexample](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/29).

- [C063](research/claims/C063.md) gives the exact halting degree for either switch with a reset and simultaneous filtered updates. [Theorem 17.8](four/four.pdf#page=33) shows that a cycle of readable slots is necessary and sufficient. [Two-slot replay](experiments/records/E063.md). The vector result is on paper.
- [C062](research/claims/C062.md) checks the positive implication of Theorem 17.2 for both encoded switches and recovers the delayed arguments by head projection. The [clean replay](results/filtered.log) covered 433 roots and 5,124 declarations. The converse is on paper.
- [C061](research/claims/C061.md) removes the promise on F for the update of C059 against its reset. The exact criterion is recovery of a fresh variable through the filter. [Paper proof](four/four.pdf#page=28) · [Fixed head reductions](experiments/records/E061.md). The argument compares delayed inputs up to a finite depth that depends on the surrounding context.
- [C060](research/claims/C060.md) gives a [necessary finite test](four/four.pdf#page=27). One branch must expose a variable or admit a return at two different lengths with an idle primitive head on fresh inputs at the longer length. It is insufficient by C059. With no responses the head shapes must eventually repeat on that branch.
- [C059](research/claims/C059.md) gives a halting reduction against a fixed reset. In both outcomes neither branch responds or goes dark on any list. The first has infinitely many distinct prefix classes, each returning with one more input. [Paper proof](four/four.pdf#page=25) · [Finite tests](experiments/records/E059.md).
- [C057](research/claims/C057.md) gives a generator whose two choices never return a variable on any fresh argument list. [Lean](weak/Register.lean#L202-L223) checks the counterexample to the two-path test and the halting equivalences for a compiled family. [C058](research/claims/C058.md) · [411-root replay](results/register.log) · [72 paths and 528 slots](experiments/records/E057.md).
- [C056](research/claims/C056.md) excludes generation without responses if each program has a finite darkness threshold or only finitely many prefix classes along words returning to a finite alphabet. This gives [a second halting-degree promise](four/four.pdf#page=25) against a resetting competitor. The argument is on paper.
- [C054](research/claims/C054.md) gives an exact test for a fixed letter against B when B x has no idle reduct for fresh x. With this promise the problem has the degree of halting. Requiring both the promise and generation gives a complete index set for differences of two computably enumerable sets. [Paper proof](four/four.pdf#page=17) · [Complexity](four/four.pdf#page=21).
- [C055](research/claims/C055.md) excludes all systems in which every alternative goes dark on a finite list of fresh inputs. With one additional alternative it gives a sufficient obstruction under a survival condition. The new projection is on paper. [E054](experiments/records/E054.md) checks finite examples.
- [C052](research/claims/C052.md) proves a weaker sufficient test. The variable may remain if it is supplied with an argument. The test is Σ⁰₁-complete and independent of arity. [C053](research/claims/C053.md) checks the construction, arity transfer and machine equivalence in Lean. [356-root replay](results/carrier.log). The converse fails for both switches by C058.
- [C051](research/claims/C051.md) proves halting hardness with one removable letter and no erasure, using one idle competitor for K, S and I. [E051](experiments/records/E051.md) checks 207 finite visits. The general argument is on paper.
- [C050](research/claims/C050.md) proves [halting hardness](four/four.pdf#page=12) for idle inputs even if neither choice reaches a bare letter and the erasure test fails on every input. Only the program-indexed family has a matching upper bound here.
- [C044](research/claims/C044.md) gives one closed input and one source for both switches. They generate in context despite failing the finite erasure test. This [ordinary proof](four/four.pdf#page=10) uses lambda confluence only for the obstruction. No Lean proof of this result is claimed.
- [C033](research/claims/C033.md) shows all positive hole counts agree on every input of each family, with the source unchanged.
- [C030](research/claims/C030.md) gives the exact first-jump degree for direct generation. [C032](research/claims/C032.md) separates that problem from context generation.
- [C029](research/claims/C029.md) gives a sufficient pair of finite paths. [C035](research/claims/C035.md) proves a projection bound and a family equivalent to halting even though the parameter has an idle head and direct generation never works.
- [C043](research/claims/C043.md) excludes an ordinary program implementing the chosen letter on open arguments. When the letter is K or I this decides the case with a promised variable head at its defining arity. [Section 10](four/four.pdf#page=9) is on paper.
- [C041](research/claims/C041.md) gives a many-one reduction from the unary problem to the nullary one. [C042](research/claims/C042.md) shows the nullary problem is equivalent to the unary problem plus three fixed-letter cases using at most thirteen queries chosen in advance. These two proofs are on paper.
- [C039](research/claims/C039.md) characterizes direct generation and the weaker finite erasure test. Both are Σ⁰₁-complete and independent of arity. The second test is sufficient and can miss a generator.
- [C040](research/claims/C040.md) transfers full nullary generation to unary generation over the letters left after removing the ordinary atoms either alternative can reach. A separation requires exactly one removal and failure of the test in C052.
- [C038](research/claims/C038.md) excludes both switches at M = S K. The projection also works when the second nullary alternative is S K g for any closed ordinary g.

Each [paper](README.md#papers) has one editable LaTeX source and a matching PDF. [Build](papers/README.md) · [Publication checks](reviews/publication.md) · [Archive cleanup](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/37) · [Identity proof publication](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/38). No path is reserved for a future attempt. Claim a fresh worktree before making changes.

[Peng settled TLCA 10](sources/README.md). This repository studies shorter proofs and stronger results in weak combinatory logic. The [classification paper](classification/classification.pdf) gives an exact test for finite deterministic presentations. [Clean replay of 79 roots](results/classification.log) · [Reviews](reviews/classification.md).

The [degree paper](degree/degree.pdf) gives matching upper and lower bounds. [Replay of 189 roots](results/degree.log) · [Independent readings](reviews/degree.md).

- [C023](research/claims/C023.md) classifies one hole, repeated holes and every exact positive count as Σ⁰₃-complete. Checking a supplied pair is Π⁰₂-complete.
- [C024](research/claims/C024.md) rules out computable bounds on the smallest working pattern, even with arbitrary sources.
- [C025](research/claims/C025.md) proves the equivalences in Lean for arbitrary pulse programs. The fixed search controller and hierarchy facts are ordinary mathematics. Only the length of a prefix in one deterministic rule needs to vary.

The [competing-rule paper](choice/choice.pdf) separates a decidable ground fragment from an undecidable decision problem. [Clean replay of 142 roots](results/choice.log) · [Reviews](reviews/choice.md).

- [C015](research/claims/C015.md) separates closed bare generation, single and repeated holes and gives the decision boundary.
- [C016](research/claims/C016.md) extends the marker obstruction to a finite list of closed dark alternatives.
- [C017](research/claims/C017.md) excludes a decision algorithm already for SKI with one extra nullary symbol and two rules. [C020](research/claims/C020.md) proves the same statement with all arities positive.
- [C018](research/claims/C018.md) proves the exact profile criterion for nullary rules. The [standalone implementation](choice/ground.md) returns witnesses and includes the separation examples.
- [C022](research/claims/C022.md) counts all 1,024 normalized two-symbol ground tables with right sides of at most two leaves. The [ordinary count](choice/binary.pdf) agrees with every [solver comparison](results/binary.log).
- [C010](research/claims/C010.md) classifies precisely the systems of C008. A nonempty system works exactly when its nullary rules form a chain through all symbols ending in two copies of the first. [Decision theorem](weak/Classification.lean#L60-L68).
- [C011](research/claims/C011.md) rules out two different head behaviours by permitting a guarded deletion in a proof relation.
- [C012](research/claims/C012.md) classifies the nullary case and proves the bound on the test.
- [C013](research/claims/C013.md) uses finite head paths at fixed addresses to force a divergent closed translation.
- [C006](research/claims/C006.md) bounds both factors of a reachable application with a fixed local reduct, up to SKI conversion. The uniform version yields Peng's Theorem 8.2. The [review](reviews/factors.md) distinguishes the scopes.
- [C007](research/claims/C007.md) rules out a common outside exit or pairwise joins as substitutes. [Review](reviews/boundary.md).
- [C008](research/claims/C008.md) covers finite recursive rule systems with a K realizer or with an erasable argument and an arity of at least two. Repeated holes are allowed. [Review](reviews/signatures.md).
- [C004](research/claims/C004.md) excludes any fixed one-hole context in weak SK and SKI. The proof uses [finite ranks](research/claims/C002.md) and the [order lemma](research/claims/C003.md). [Checked sources](weak/README.md) and [review](reviews/lift.md).
- [C001](research/claims/C001.md) gives a checked branching lambda generator. [Integration and verification](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/1) at e7d18d1.

## Limits

C010 resolves the classification for one unconditional rule of fixed arity per symbol. There is no remaining case in that grammar. The empty signature works vacuously for open sources. For competing rules C015 settles whether a general decision procedure exists. C023 proves the matching Σ⁰₃ lower bound. C034 lowers the upper bound on alphabet size to four. Whether three or fewer suffice is open here. Pattern matching and strong reduction are separate questions. The finite list in C006 remains existential. The original problem statement is unchanged.

[Issues](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues?q=is%3Aissue) record ownership and revisions. The [paper](negative/ranks.pdf) follows the finite tests. The [comparison](research/approaches/A005.md) explains the difference in scope. No priority claim is made.
