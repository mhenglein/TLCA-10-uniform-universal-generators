# A finite set of tests for each term

Run `./weak/verify.sh` from the repository root with Git, Python 3.9+ and Lean 4.36.0 on PATH. The first run fetches [Peng's Lean library](https://github.com/Galuisss/double-fixed-points-and-uniform-universal-generators/tree/075d307f1acc50eb6585c66221867a56ddab7cd6). No mathlib is required. The [clean run](../results/weak.log) includes Lean kernel replay and Nanoda. The script rejects missing roots, changed upstream names and unexpected axioms.

## Restricted SKI switches

Run `./weak/verify-terminal.sh` separately. It checks [164 roots](TerminalAudit.lean), the [axioms of each root](terminal-axioms.txt), [150 upstream names](terminal-names.txt) and the export in both kernels. The historical 29-root log predates local extraction. The next 42-root log predates [the concrete reader](../reviews/column114.md). The 54-root check predates [the direct reduction](../reviews/matrix115.md). The 86-root check predates [normal inputs](../reviews/normal116.md). The [119-root check](../results/terminal-normal.log) predates numerical certificates. The separate 794-root script covers the original weak obstruction, shared files and other extensions. The [GitHub job](../.github/workflows/weak.yml) runs them in sequence, broad first.

[The numerical formulas](TerminalNumbers.lean#L47-L92) use [postfix codes](TerminalSyntax.lean) and [certificates for arbitrary finite paths](TerminalPaths.lean#L88-L134). They retain literal targets, including bare Z. The [existence test](TerminalUpper.lean#L76-L143) makes the root proper without changing the source. The [direct compositions](TerminalNumbers.lean#L95-L143) include every positive hole count. [Run the example](../reviews/paths117.md#run-the-numerical-example) · [Current audit](../results/terminal-paths.log) · [Scope and reviews](../reviews/paths117.md).

[The normal family](TerminalNormalMatrix.lean#L24-L103) uses one ordinary context per finite expression. [The numeral decoder](TerminalNormalChain.lean) adapts the pair method credited by [Tromp](https://tromp.github.io/blog/2021/11/05/sk-numerals) to Felgenhauer. Lean proves [normality of the stored code](TerminalNormalShell.lean), [the exact size](TerminalNormalSize.lean), the reduction for both arities and [positive and negative controls](TerminalNormalControls.lean). The paper chooses one universal expression for both lower bounds.

[The direct reduction](TerminalMatrix.lean#L137-L171) starts from [finite primitive recursive syntax](TerminalPrimitive.lean). [Compilation](TerminalPrimitiveSKI.lean), [bounded tests](TerminalBounded.lean) and [the evaluator](TerminalEvaluator.lean) supply the exact calculation. [Controls](TerminalMatrixControls.lean) include a nonzero row and failure at a later column. [Extraction](TerminalReadout.lean#L102-L130) uses only the computed value. The paper supplies the arithmetic normal form theorem, the argument for computability and the degree calculation.

[The general degree reduction](TerminalResult.lean) assumes two finite machine specifications. [The concrete reduction](TerminalConcrete.lean) supplies the [coding](TerminalCoding.lean) and the [fixed reader](TerminalColumn.lean), leaving just the value machine. [The two concrete programs](TerminalControls.lean) have no machine hypotheses. They show how the same closed switch input can support a successful pattern with both a relevant and an irrelevant index.

## What Lean checks

[RankProof.markerBound](Lift.lean#L96-L101) gives one bound for every fixed pair X and C. The same bound covers both bases. Neither X nor C has to be closed. For every i at or above the bound, X cannot reduce to C[K K Pᵢ], where P₀ = S and Pᵢ₊₁ = K Pᵢ. [noSK and noSKI](Lift.lean#L110-L116) follow. One hole is built into the context type. The bare hole is allowed. Every step is a forward contraction.

| File | Role |
| --- | --- |
| [Budget](Budget.lean) | A rank gives a finite set of indices for each term. Reduction can only remove indices. A fixed budget protects every sufficiently large index. |
| [Events](Events.lean) | For each selected head contraction, value is the largest successful index plus one, or zero if none succeeds. A pending slot can also satisfy a test. |
| [Project](Project.lean) | The word records values in head order. A projection sends later positive observations back to earlier ones and exactly matches all sufficiently high values. |
| [Rigidity](../trace/Rigidity.lean) | Bound the first positive value on an intermediate word using a common subsequence. |
| [Detour](Detour.lean) | Visit tests a reachable intermediate term with an exit shared with a small source. Permanently pending tests all hold on one argument. |
| [Lift](Lift.lean) | Lifted keeps Visit indices above a cutoff for the small pool. This gives a rank that can detect a marker one layer farther out. |
| [Controls](Controls.lean) | Exercise closedness, identity, duplication, reduction inside an argument and a stuck open head. |

## Dependency boundary

The [inventory](weakcl.txt) names all WeakCL names in the six-root export, including generated names. It includes Peng's syntax and markers, disjoint developments, confluence, finite bounds, head steps, spine transport and the permanently pending argument lemma. The build imports WeakCL.Occurrences, which **builds** WeakCL.Replacement transitively. The exported proof **uses** no conversion-class control, finite replacement theorem, event counting comparison or upstream impossibility theorem. See the [audit and review](../reviews/lift.md). The proof shares ideas and infrastructure with Peng.

## Literal recurrence on reset inputs

[ClockColors](ClockColors.lean#L146-L199) commutes colored reductions. [ClockBox](ClockBox.lean#L65-L106) proves that a fixed protected position yields a unique output. [ClockResult](ClockResult.lean#L108-L157) relates repeated literal reducts to a finite list of outputs at unboundedly many input lengths. The parameters can be open. [Controls](ClockResult.lean#L159-L207) include a closed expanding chain. The [paper](../four/four.pdf#page=44) gives the rest of the switch reduction. [Proof scope](../research/claims/C071.md) · [Clock replay](../results/clock.log). Lean and Nanoda checked 5,427 declarations. The audit covers 551 roots, 191 upstream names and three axioms. These counts precede the finite certificate.

## Simultaneous bounds on all prefixes and arguments

[SpineTrace](SpineTrace.lean) gives an entry-time bound using all consumed arguments. [SpineSource](SpineSource.lean#L225-L288) supplies one budget for every prefix and every argument, with a converse under a uniform exit. [Examples](SpineSource.lean#L312-L336) include a fixed source with unbounded lengths. [Proof scope](../research/claims/C068.md) · [Clean verification](../results/spine.log). This run had 513 roots, 191 upstream names, three axioms and 5,292 checked declarations. The counts below describe the individual releases.

## Finite factors and recursive rules

The same command checks the [companion paper](../extensions/factors.pdf). The six original roots still have their own export and the same dependency check. The original second export added [30 named theorems](Audit.lean#L6-L35). The simultaneous bound below adds a further 39. Lean's kernel and Nanoda replay the union. See the [clean log](../results/extension.log), [expected axioms for each extra theorem](extension-axioms.txt) and [30 additional upstream names](extension-names.txt). In this larger proof we use conversion, subterm control, depth and uniqueness of normal payloads. We adapt Peng's finite replacement idea in Controlled.lean. Neither export uses his finite replacement theorem or impossibility result.

| File | What to check |
| --- | --- |
| [BoundsExt](BoundsExt.lean) | The source and exit conditions restrict opposite sides of a join. A single rank detects failure of a source bound. |
| [Factors](Factors.lean) | Theorem 1 bounds both sides of an application with a common local reduct. |
| [Controlled](Controlled.lean) | The uniform statement implies Peng's Theorem 8.2 for bounded depth. |
| [Boundary](Boundary.lean) | A closed SK family has pairwise joins and a global exit, yet no common local reduct. |
| [Compiler](Compiler.lean) | Finite recursive rules simulate forward in weak SKI. |
| [Signatures](Signatures.lean) | Theorem 2 covers any fixed positive number of identical holes. |
| [Examples](Examples.lean) | A definable projection, erasure without a projection, and a system that generates every tree. |

## Exact classification

The [classification paper](../classification/classification.pdf) treats exactly one unconditional saturated rule per symbol. Read [Rules and Step](Compiler.lean#L6-L42), [Uniform](Signatures.lean#L91-L107) and [classify](Classification.lean#L14-L28) together. The new [audit](ClassAudit.lean) adds 43 roots. The script verifies the previous two inventories separately, checks the exact [axioms per new root](class-axioms.txt) and replays the combined export once. That release has 79 roots, the same 188 upstream names as the preceding release and three standard axioms. [Fresh run](../results/classification.log) · [Independent reviews](../reviews/classification.md).

| Files | Role |
| --- | --- |
| [Closing](Closing.lean), [HeadBound](HeadBound.lean) | Closing the original diagram lets us project to a finite head run whenever a required instance is reachable and reaches idle. |
| [Opaque](Opaque.lean), [Prune](Prune.lean) | The guard uses ordinary reduction. Prove invariance under the extra deletion, then the move square. |
| [Observation](Observation.lean), [Align](Align.lean), [Visits](Visits.lean) | Rework the observation argument for a head path that stops descending at the outermost permitted deletion. |
| [Shield](Shield.lean), [Nonerasing](Nonerasing.lean) | Separate the codes and transfer the bound back along the simulation. No assumption on omitted or copied parameters. |
| [Ground](Ground.lean) | Project a chosen hole by unique first split. Prove the walk bound and both directions of the ground test. |
| [Classification](Classification.lean) | Combine both obstructions. Prove the exact criterion, a proper one-hole witness, and the executable test with positive and negative controls. |

After `./weak/verify.sh`, to try the test locally from the repository root run

```sh
cd weak
LEAN_PATH="$PWD/build:$PWD/source/.lake/build/lib/lean" lean --stdin <<'LEAN'
import Classification
open Presentation
#eval decideUniform (Check.fork 0)
#eval decideUniform (Check.fork 1)
#check decideUniform_iff
LEAN
```

The answers are true and false. The two systems differ only in the last symbol of the final rule. See [Check](Classification.lean#L70-L110) to supply another presentation.

## Competing rules

Run the same `./weak/verify.sh` from the root. [ChoiceAudit](ChoiceAudit.lean) adds 63 roots to the three earlier inventories. That release checked 142 statements with 191 names from WeakCL. The [three added names](choice-names.txt) are generated facts for injectivity of variable and application constructors. [Exact axiom reports](choice-axioms.txt) are compared on every run. The union is propext, Classical.choice and Quot.sound. The [clean replay](../results/choice.log) checked 3,940 declarations with Lean and Nanoda.

| Read | What to check |
| --- | --- |
| [Choice](Choice.lean) | Fixed arity, local alternatives, both hole counts, empty case and the one-rule specialization. |
| [Inert](Inert.lean) and [InertTable](InertTable.lean) | Closed choices, preserved paint, transfer of the earlier marker theorem and the literal four heads. |
| [Gate](Gate.lean) | Loop, menu and reader diagonal. |
| [Machine](Machine.lean), [MachineRun](MachineRun.lean), [MachineChecks](MachineChecks.lean) | Word encoding, forward simulation and no deciding two-stack program on the coded family. [Section 3](../choice/choice.pdf) gives the ordinary reduction from arbitrary algorithms. |
| [UnaryChoice](UnaryChoice.lean) | Each unary contraction is a legal nullary contraction in its left child. Both competing rules use their argument exactly once. |
| [Source](ChoiceGround.lean), [profiles](ChoiceGroundProfile.lean), [actions](ChoiceGroundAction.lean) | Exact ground characterization. [The paper](../choice/choice.pdf) proves the finite size bounds. [The Python solver](../choice/ground.md) runs independently. |
| [Ground examples](ChoiceGroundChecks.lean) | Uniform without Single, and Single without Bare. |

The release checks earlier proofs in the same export. For the 79-root classification release alone, see the [earlier record](../results/classification.log).

## Exact degrees

Run `./weak/verify.sh`. The [paper](../degree/degree.pdf) classifies the two existence problems and the supplied-pair test. [RowResult](RowResult.lean#L41-L96) states the formal equivalences. Read Signal.single_iff, uniform_iff, exact_iff and supplied_iff. The last one assumes that a productive input entails productivity at zero. The ordinary proof enforces that hypothesis only for the supplied-pair reduction.

| Files | Scope |
| --- | --- |
| [Row](Row.lean) and [RowPrint](RowPrint.lean) | Two stacks, pulse counts, input order and exact printing of every closed term. |
| [RowStage](RowStage.lean) and [RowGuard](RowGuard.lean) | Every intermediate step with a protected prefix, even when the counter tail can reduce. |
| [RowCost](RowCost.lean) | Preservation and a numerical obstruction for every starting term. |
| [RowTable](RowTable.lean) | The bijection on the full alphabet, finite lists of bodies and both directions on single steps and paths. |
| [RowChecks](RowChecks.lean) | A perpetual signal, silence, and exactly i pulses on input i. |
| [RowFixed](RowFixed.lean) and [DegreeBound](DegreeBound.lean) | One variable deterministic body. Every successful pattern bounds the least productive input. |

[DegreeAudit](DegreeAudit.lean) compares the [47 axiom reports](degree-axioms.txt) exactly. An isolated export checks the seven upstream names, all from WeakCL.Star. That release checked 189 roots and 191 upstream names before replay in both kernels. The [clean checkout](../results/degree.log) passed with 4,360 declarations. The construction of a fixed search program from a complete predicate, effective coding and arithmetic hierarchy results are ordinary proofs. See the [proof appendix](../degree/details.pdf), [C023](../research/claims/C023.md) and [review](../reviews/degree.md).

## Four symbols

[The first four-symbol audit](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/beb6f588a9477c19d0cd72e2cb72b01066fb1c9a/weak/FourAudit.lean) added [80 exact axiom reports](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/beb6f588a9477c19d0cd72e2cb72b01066fb1c9a/weak/four-axioms.txt). The [clean run](../results/four.log) checked 269 roots, 191 WeakCL names and exactly propext, Classical.choice and Quot.sound. Lean and Nanoda accepted 4,693 declarations.

| Module | What to read |
| --- | --- |
| [SharpStop](SharpStop.lean), [SharpMachine](SharpMachine.lean), [Sharp](Sharp.lean) | Head time, failure to halt and the four iff statements with halting. |
| [Splice](Splice.lean), [SpliceStrict](SpliceStrict.lean) | Finite open paths, enumeration, the no-peak proof and the two strict examples. |
| [PlugOnce](PlugOnce.lean) | Same source, independent targets, and the two hole-count equivalences. |
| [Mixed](Mixed.lean) | The common-ancestor obstruction and an idle family with no direct generator. |
| [Pack](Pack.lean) | Literal affine substitution, two-library lookup and token reductions. |

For the [SKI switches](../four/four.pdf), the [two-copy counterexample](../research/claims/C044.md) refutes necessity of the finite erasure test on paper. [C109](../research/claims/C109.md) later determined both degrees. For [four arbitrary rows](../packing/packing.pdf), the rest of the reduction uses the history, cost and hierarchy arguments in the paper. The formal table in RowResult has a different alphabet.

### Distinct identity implementations

[Shadow](Shadow.lean) excludes the parameter S K, even with the second nullary alternative generalized to S K g for any ordinary closed g. See [Section 5](../four/four.pdf#page=4). Its ten additional declarations brought [FourAudit](FourAudit.lean) to 90 roots and the combined check to 279. The [earlier log](../results/shadow.log) reports the same 191 WeakCL names and the same three axioms. Both kernels accepted 4,742 declarations.

### Response tests and switch arity

[HeadChoice](HeadChoice.lean) proves the two finite tests in [Section 6](../four/four.pdf#page=5). [Delay](Delay.lean) transfers open responses. [Alphabet](Alphabet.lean) compares target alphabets for the same source, including a single pattern obtained from a finite cover. These 47 additional roots bring FourAudit to 137 and the combined count to 326. The [clean replay](../results/response.log) verifies the same three axioms and 191 upstream names. Both kernels accepted 4,893 declarations. The arithmetic hierarchy conclusions remain on paper.

### Keeping the output in the caller

[CarrierStream](CarrierStream.lean) and [Carrier](Carrier.lean) prove the new [two-path criterion](../four/four.pdf#page=15) sufficient. See [C053](../research/claims/C053.md) for the exact assumptions. The closed stream includes Z, and each skip is implemented by actual reductions. The first path preserves the call. The second produces a fixed remnant when the state is supplied. The 30 new roots bring FourAudit to 167 and the combined count to 356. The [clean replay](../results/carrier.log) verifies the same three axioms and 191 upstream names. Lean accepted the export and Nanoda checked 4,958 declarations. The next result disproves necessity.

### A state kept inside the output

[Silent](Silent.lean) proves that a list of closed ordinary alternatives without responses fails the two-path test. [Register](Register.lean) gives a pair that still generates and a program family satisfying the same negative condition. The [exact statements](../research/claims/C058.md) apply to both arities. The updated [axiom audit](four-axioms.txt) includes 55 additional roots. The [public-clone run](../results/register.log) checked 222 four-symbol roots, 411 total and 191 upstream names. Lean and Nanoda accepted the combined export with 5,077 declarations. The argument about bounded prefix classes in [Section 16](../four/four.pdf#page=23) is on paper.

## Arbitrary filters

[Filtered](Filtered.lean) proves the decoder, existence for every readable filter on both encoded switches and the projection of the open update onto its delayed arguments. [C062](../research/claims/C062.md) maps the statements and controls. The converse and the degree argument are on paper. The [clean verification](../results/filtered.log) covers 433 roots with 191 upstream names and 5,124 declarations. The extra 22 roots use only propext and Quot.sound in total. Run `./weak/verify.sh` as above.

## Saving the competing call

[SavedImage](SavedImage.lean) proves an obstruction to the applied-variable test via a second derivation for each blocked call. [SavedStore](SavedStore.lean) verifies its protected slot. [SavedWalk](SavedWalk.lean) checks generation and a common initializer for all three letters. [SavedResult](SavedResult.lean) extends the separation to every responding program and checks both machine equivalences. See [C066](../research/claims/C066.md) for the exact scope. The [clean audit](../results/saved.log) adds 41 roots, bringing the total to 474, with 191 upstream names and the same three axioms. Both kernels accepted 5,209 declarations.

[Pending](Pending.lean#L159-L172) and [Profiles](Profiles.lean#L108-L124) transfer the same literal observation between two ordinary terms. [Period](Period.lean#L76-L127) proves periodicity after enough hits and gives a finite certificate for recurrence. The exit table is noncomputable. The threshold and the paths in a certificate require no table. [Scope](../research/claims/C076.md) · [Period replay](../results/period.log). Lean and Nanoda checked 5,548 declarations, with 572 audited roots, 191 upstream names and the same three axioms.

## Prefixes containing few exceptions

[Erasure](SparseReset.lean#L76-L110), [orbit bounds](SparseOrbit.lean#L55-L85) and [the scan](SparseWord.lean#L57-L101) prove [Lemma 28.1](../four/four.pdf#page=62). The continuation is arbitrary. The hypothesis remains a literal exit from a finite list. [Controls](SparseChecks.lean) · [Exact scope](../research/claims/C081.md) · [Fresh replay](../results/sparse.log). Lean 4.36.0 and Nanoda accepted 5,626 declarations. The combined audit has 596 roots and 191 upstream names. Run `./weak/verify.sh`.

## Reading positions across a cut

[ReadPath](ReadPath.lean) and [ReadFresh](ReadFresh.lean) describe free readings. [ReadCover](ReadCover.lean#L87-L131) characterizes their absence in maximal calls. [ReadCut](ReadCut.lean#L88-L105) proves the general cut. [ReadPositions](ReadPositions.lean#L106-L125) proves [Lemma 30.2](../four/four.pdf#page=71) and propagates the first marks of a supplied two-loop family. The existence of the loops and the necessity theorem are on paper. [Scope](../research/claims/C084.md) · [Controls](ReadChecks.lean) · [Indexed controls](ReadPositions.lean#L130-L162) · [Replay](../results/read-cut.log). Run `./weak/verify.sh` with Lean 4.36.0. Both kernels checked 5,777 declarations, with 639 audited roots and the same 191 upstream names.

## One input processing two lists

[The numerical retention condition](ListRetention.lean#L49-L53) holds for [dark terms](ListRetention.lean#L60-L73). [Lifting](ListLift.lean#L107-L113), [classes](ListClasses.lean#L45-L65) and [all words](ListPrefix.lean#L33-L40) extend one finite exit to a bound on the possible classes for all shorter words over the input pool. The [actual update](ListDisplay.lean#L26-L44) and [second list](ListRecover.lean#L81-L90) give the [full source estimate](ListRecover.lean#L94-L108). [C086](../research/claims/C086.md) states the limits. Run `./weak/verify.sh` with Lean 4.36.0. [Controls](ListChecks.lean) · [Replay](../results/list-transfer.log). Both kernels accepted 5,919 declarations, with 691 audited roots and 191 upstream names.

### Two matching displays

[The display relation](MaskShift.lean#L10-L20) permits different variable calls avoiding the future names. [The shift](MaskShift.lean#L75-L81) allows prefixes convertible to the displayed trees. [The bound](MaskCount.lean#L94-L109) uses small counts at arbitrarily large lengths. [C088](../research/claims/C088.md) explains the hypotheses. Run `./weak/verify.sh` with Lean 4.36.0. [Controls](MaskChecks.lean) · [Replay](../results/mask-shift.log). Lean and Nanoda checked 6,013 declarations, with 725 audited roots and 191 upstream names.

### Directed comparisons and the finite prefix table

[Directed](Directed.lean#L30-L73) recovers an exact high match and splits it. [DirectedPath](DirectedPath.lean#L97-L102) bounds every state of a path between members of a finite pool given the [edge hypothesis](DirectedPath.lean#L21-L29). [DirectedTable](DirectedTable.lean#L44-L66) assumes the representatives and proves the common budget. [Controls](DirectedChecks.lean) test loss, insertion and failure without an exact match. The [20 new roots](FourAudit.lean#L535-L554) bring the [audit](../results/directed.log) to 745 with 191 upstream names, the same three axioms and 6,115 declarations checked in both kernels. [Scope](../research/claims/C090.md) · [Verification](../four/four.pdf#page=131).

## Exact projections

[Singleton pullback](SelectorSingle.lean#L25-L72) uses whole variable calls. [Paint](SelectorChain.lean#L12-L19) allows a mark on either side. [Recovery](SelectorChain.lean#L82-L102) and [restoration](SelectorRestore.lean#L33-L60) identify the exact prefix and the marked suffix under a bare-response hypothesis. [Controls](SelectorChecks.lean) include a counterexample with a different terminal. The [23 additional roots](FourAudit.lean#L555-L577) use at most propext and Quot.sound. The [audit](../results/selector.log) has 768 roots, 191 upstream names, the same three axioms overall and 6,165 declarations checked in each kernel. [Scope](../research/claims/C093.md) · [Verification](../four/four.pdf#page=131). The switch simulation and its uniform bound are paper proofs.

## The selected prefix

[Label](SelectedLabel.lean#L8-L13) names disjoint calls by inert variables. [Selected.selected](SelectedPrefix.lean#L48-L61) extracts one stable head name and a prefix of the original head answer reducing componentwise to the selected call. [Tests](SelectedControls.lean#L14-L51) distinguish two occurrences, copy a name, rule out a primitive mark and refute the reverse path. The [15 added roots](FourAudit.lean#L578-L592) use at most propext and Quot.sound. [Both kernels](../results/selected.log) accepted 6,195 declarations for the 783-root audit, with the same three axioms overall and 191 upstream names. [Scope](../research/claims/C095.md) · [Verification](../four/four.pdf#page=132). Simulating actual fillings and deriving the switch result are paper steps.

### Future names and head arguments

[OldSteps.projectPath](OldSteps.lean#L55-L66) carries a fixed predicate on contracted redexes to the corresponding operands at a variable head. [OldSteps.projectOld](OldSteps.lean#L95-L104) preserves absence of each specified variable at each operand. [Controls](OldSteps.lean#L107-L134) include copying a redex and an inadmissible erasure. The [11 new roots](FourAudit.lean#L593-L603) use at most propext and Quot.sound. [Dual replay](../results/old.log) covers 794 roots, 193 names in WeakCL and 6,219 declarations. The full axiom union also includes Classical.choice. [Scope](../research/claims/C099.md) · [Verification](../four/four.pdf#page=132). The two switch applications are paper arguments.
