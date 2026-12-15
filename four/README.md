# How much choice does SKI need?

[Read the PDF](four.pdf) · [Edit the LaTeX](four.tex) · [Build](../papers/README.md)

**15 December 2026.** [Theorem 42.1 and proof](four.pdf#page=132) give Σ⁰₃-complete existence and Π⁰₂-complete testing for either switch, for one hole and every positive count. A [worked example](four.pdf#page=136) prints the literal switch. The [negative proof](four.pdf#page=140) rules out every source when there is no productive row. [Precise claim](../research/claims/C109.md) · [Proof notes](../notes/2026-12-14-gates-terminal.md) · [Lean reduction](../weak/TerminalResult.lean) · [Checks and assumptions](../reviews/gates109.md).

[Theorem 47.1](four.pdf#page=154) gives explicit numerical tests for a supplied pair, a prescribed source and unrestricted existence. [Lemma 47.2](four.pdf#page=155) shows that a list of step choices suffices, even when an argument is copied or erased. [Example 47.3](four.pdf#page=156) · [Lean](../weak/TerminalNumbers.lean#L47-L143) · [Run the example](../reviews/paths117.md#run-the-numerical-example) · [Scope](../research/claims/C117.md).

[Theorem 46.1](four.pdf#page=150) obtains both degrees on a single sequence of ordinary normal forms. Only the number of S letters above one K varies. [The pair calculation](four.pdf#page=151) decodes this number. A new selector keeps the entire program normal. [Corollary 46.5](four.pdf#page=153) gives the pattern bounds on this sequence. [Precise claim](../research/claims/C116.md) · [Lean](../weak/TerminalNormalMatrix.lean#L24-L103) · [Checks and limits](../reviews/normal116.md) · [Prior work on SK numerals](../sources/README.md#a-fixed-normal-input-context-15-december-2026).

[Theorem 45.1](four.pdf#page=148) removes both machine premises. Starting with a finite primitive recursive expression, [the compiler](../weak/TerminalPrimitiveSKI.lean) builds a closed program. [Lean proves the equivalences](../weak/TerminalMatrix.lean#L137-L171) for both switches. [Section 45.3](four.pdf#page=150) explains which steps use classical computability theory on paper. [Checks](../reviews/matrix115.md).

[Proposition 44.1](four.pdf#page=146) gives the fixed reader. [Lean checks the coding](../weak/TerminalCoding.lean) and [all runs of the reader](../weak/TerminalColumn.lean). The [specialized reduction](../weak/TerminalConcrete.lean) needs only a specification of the variable machine. [Review](../reviews/column114.md) · [Finite controls](../experiments/records/E114.md).

[Theorem 43.1](four.pdf#page=142) gives the degree of bounding the least successful pattern with unrestricted source size. A bound required to return on all inputs needs the third jump. Under a promise of generation a procedure needs just the second jump. [Corollary 43.4](four.pdf#page=144) characterizes the compiled family for a total function g. Some value must occur infinitely often. [Lean extraction](../weak/TerminalReadout.lean) · [Two concrete programs](../weak/TerminalControls.lean) · [Verification boundary](../reviews/pattern113.md). These results concern the extensions. Peng solved the original question.

The [same-input question](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/110) remains open. Can the immediate switch work for a closed M when the applied switch fails for that same M?

[The unary problem reduces to the immediate one](four.pdf#page=7). The [remaining comparison](four.pdf#page=8) uses three fixed letters. [Requiring complete erasure fails](four.pdf#page=10).

[Many-one reduction](../research/claims/C041.md) · [Degree comparison](../research/claims/C042.md) · [Single-letter obstruction](../research/claims/C043.md) · [Generation without finite erasure](../research/claims/C044.md) · [Halting outside both tests](../research/claims/C050.md). These are paper proofs. The two-copy example rules out the proposed converse of the finite test.

[Hole counts](../weak/PlugOnce.lean) · [Idle parameters](../weak/Mixed.lean) · [Identity implementations](../weak/Shadow.lean) · [Open responses](../weak/HeadChoice.lean) · [Delay](../weak/Delay.lean) · [Target alphabet](../weak/Alphabet.lean) · [Review](../reviews/four.md) · [Replay](../results/response.log)

[One competitor for all letters](four.pdf#page=13) gives the halting lower bound with a single removable letter. Compare [the same bound without a removable letter](four.pdf#page=12). These are paper proofs.

[The new sufficient test](four.pdf#page=15) passes even on the earlier counterexample. It requires two paths, one to preserve a call and one to supply arguments to surviving variables. The [test](../research/claims/C052.md) is not necessary in general. [Lean stream](../weak/CarrierStream.lean) · [Lean proof](../weak/Carrier.lean) · [Updated audit](../results/carrier.log) · [Finite controls](../experiments/records/E051.md)

[Section 14](four.pdf#page=17) proves the new criterion necessary for K, S or I against B when B x has no idle reduct. This condition is a promise. See [the two meanings of the degree question](four.pdf#page=21). The same proof gives [a wider obstruction](../research/claims/C055.md). The projection and both complexity arguments are on paper. The [slot](../weak/BoundsExt.lean#L168-L186) and [factor](../weak/Factors.lean#L143-L152) bounds they use are checked in Lean. [Marker examples](../experiments/records/E054.md)

[Section 15](four.pdf#page=22) gives a generator despite failure of both tests. A branch updates a stored term and never has to return it. See the [Lean separation](../weak/Register.lean#L202-L223), [projection](../weak/Silent.lean#L182-L260), [kernel replay](../results/register.log) and [literal paths](../experiments/records/E057.md).

[Section 16](four.pdf#page=23) bounds the prefixes of computations that can return to a finite set up to conversion. This gives [an exact promise against a reset](four.pdf#page=25). These are paper arguments using [ordinary finite control](../weak/Controlled.lean#L108-L115).

[Theorem 16.4](four.pdf#page=25) gives a fixed reset with infinitely many returning prefixes on both outcomes of a halting reduction. The [proof](../research/claims/C059.md) is on paper. [Bracket and reset checks](../experiments/records/E059.md)

[Proposition 16.6](four.pdf#page=27) extracts a [finite necessary test](../research/claims/C060.md). It forces eventual periodicity of the idle head shapes of one choice when neither exposes a variable. Theorem 16.4 refutes sufficiency.

[Theorem 17.2](four.pdf#page=28) removes the restriction on the filter in Theorem 16.4. The [proof](../research/claims/C061.md) uses a comparison that preserves arbitrarily long K chains even at level zero. [Replay of the three fixed head paths](../experiments/records/E061.md). [Lean decoder](../weak/Filtered.lean#L65-L76) · [Generation](../weak/Filtered.lean#L208-L233) · [Verification scope](four.pdf#page=128).

[Section 17.4](four.pdf#page=32) allows any finite positive number of stored values. Each slot has its own write instruction and sees a filter of the old vector. [Theorem 17.8](four.pdf#page=33) gives an exact cycle test and the halting degree. [Paper proof](../research/claims/C063.md) · [Two-slot example](../experiments/records/E063.md)

[Section 18.1](four.pdf#page=35) compares how late inputs are used. [Theorem 18.3](four.pdf#page=36) gives the halting degree under a promise on the first one or two inputs of a nonresponding competitor. [Proof and examples](../research/claims/C064.md). The promise does not require darkness after any finite number of inputs.

[Theorem 18.5](four.pdf#page=37) pairs any responding ordinary program with a second one that saves its entire call and independently stores the output. The two-path test always fails on this family. [Corollary 18.7](four.pdf#page=39) gives a halting lower bound even with this failure and just one removable letter. [Alternative projection proof](../research/claims/C065.md) · [Lean scope](../research/claims/C066.md) · [Response and machine theorems](../weak/SavedResult.lean#L18-L72) · [Replay](../results/saved.log)

[Theorem 19.1](four.pdf#page=40) gives the exact halting degree for a live call saved beside a filtered slot, for each fixed ordinary program that reaches the reset on a nonempty word. [C069](../research/claims/C069.md) gives the proof. [E069](../experiments/records/E069.md) checks 36 head paths and the marker example.

[Theorem 20.1](four.pdf#page=43) reduces the repeated reachability of one finite term from ordinary iterates to each switch. The proof does not need a bound on the gaps between selected successes. [C070](../research/claims/C070.md) explains why conversion does not suffice and what remains open. These two theorems are paper arguments.

[Section 21](four.pdf#page=45) fixes the iterator independently of the input and distinguishes two conditions that must hold on the same nonresponding branch. [Proposition 21.5](four.pdf#page=46) proves a halting-degree classification if some open iterate hides its argument. [C072](../research/claims/C072.md) gives details and counterexamples. The [verification section](four.pdf#page=128) separates these paper arguments from [Lemma 20.3](four.pdf#page=44) and its [checked converse on reset words](../weak/ClockResult.lean#L122-L157). [Audit](../results/clock.log)

[Theorem 22.2](four.pdf#page=47) restricts recurrence to inputs with a proof that the seed is a fixed point up to conversion. It gives Turing equivalence and a separate transfer of many-one hardness. [Proposition 22.3](four.pdf#page=49) asks what must survive if the recurring outputs avoid literal cycles. [Proof and limits](../research/claims/C073.md)

[Theorem 23.1](four.pdf#page=50) realizes exactly the many-one degree of ordinary recurrence opposite any fixed program reaching the reset on a nonempty word, including each of K, S and I. The competitor saves the whole call and uses the current iterate to choose a filter. Only finitely many unreadable steps are allowed. This is a [paper proof](../research/claims/C074.md). [Example 23.2 and finite checks](../experiments/records/E074.md)

[Theorem 24.1](four.pdf#page=53) makes ordinary recurrence Σ⁰₁-complete. [Corollary 24.5](four.pdf#page=54) gives the exact halting degree on the parameters of Theorems 20.1 and 23.1. For a fixed target it suffices to count successful indices, without deciding which terms pass the same tests. [Proof](../research/claims/C075.md) · [Lean theorem](../weak/Period.lean#L93-L127) · [Scope](../research/claims/C076.md) · [Kernel replay](../results/period.log)

[Theorem 25.2](four.pdf#page=55) proves regularity when each maximal call records only finite information about its input position and length. [Proposition 25.5](four.pdf#page=56) shows exactly when a program can reach a fixed term on arbitrarily long lists of arbitrary arguments. The repeated reset suffices, possibly with another output. [Proof and limits](../research/claims/C077.md) · [Verification scope](four.pdf#page=128)

[Theorem 26.1](four.pdf#page=57) permits any finite tree automaton on the whole symbolic reduct. Infinitude has the halting degree with return and is Π⁰₂-complete without it. [Example 26.3](four.pdf#page=59) shows what changes if the inputs can run programs. [Proof](../research/claims/C078.md) · [Finite replays](../experiments/records/E078.md)

[Theorem 27.1](four.pdf#page=60) bounds the number of hidden inputs needed to recover an exact tree. [Proposition 27.4](four.pdf#page=61) includes tests that hand all operands to another program. [Proof and scope](../research/claims/C079.md)

[Theorem 28.2](four.pdf#page=63) shows why a bounded number of exceptions in an arbitrarily long list of resets cannot support generation if none of the alternatives responds. [Theorem 28.4](four.pdf#page=64) gives the exact halting degree for a program running filtered commands, reversing the order in Theorem 17.2. [Proof](../research/claims/C080.md) · [Finite paths](../experiments/records/E080.md) · [Verification scope](four.pdf#page=128)

[The stronger Lemma 28.1](four.pdf#page=62) bounds a prefix even before an arbitrary continuation reaches a fixed finite set. All but a bounded number of prefix inputs need only be convertible to the reset. [Lean](../weak/SparseWord.lean#L95-L101) · [Scope and controls](../research/claims/C081.md) · [Replay](../results/sparse.log)

[Theorem 29.1](four.pdf#page=66) allows a tree test to ask whether a caller can recover a marked input. [Proposition 29.4](four.pdf#page=68) gives one encoding for all readable positions at a fixed address. [Theorem 29.5](four.pdf#page=69) gives a necessary test using bounded inspections even at primitive heads. It also gives a counterexample to sufficiency. [Paper proof](../research/claims/C082.md) · [Finite checks](../experiments/records/E082.md) · [Verification scope](four.pdf#page=128)

[Theorem 30.1](four.pdf#page=71) turns two readings at one node into an infinite arithmetic progression surviving every later reduction. It uses return and enough pairs of positions. [Lemma 30.2](four.pdf#page=71) needs no return. [Theorem 30.4](four.pdf#page=73) proves necessity for nonresponding switches. [Example 30.6](four.pdf#page=76) separates the tests and explains the limit. [Proof and assumptions](../research/claims/C083.md) · [Verification scope](four.pdf#page=128)

[Lean proof of the cut](../weak/ReadPositions.lean#L106-L113) · [Propagation from two loops](../weak/ReadPositions.lean#L118-L125) · [Exact hypotheses](../research/claims/C084.md) · [Replay](../results/read-cut.log). The paper supplies the two loops. [The two-command proof](../research/claims/C109.md) determines both degrees.

[Theorem 31.1](four.pdf#page=77) gives both answers even when all input positions survive and the rival resets. The same first argument processes two lists. [Proposition 31.4](four.pdf#page=78) gives the obstruction and [Proposition 31.5](four.pdf#page=79) gives a sufficient test. [Scope](../research/claims/C085.md) · [Finite checks](../experiments/records/E085.md) · [Verification](four.pdf#page=131)

[Lean proof of Proposition 31.4](../weak/ListRecover.lean#L94-L108) · [Exact hypotheses](../research/claims/C086.md) · [Controls](../weak/ListChecks.lean) · [Replay](../results/list-transfer.log). The switch induction and the halting reduction in §31 are on paper.

[Theorem 32.1](four.pdf#page=80) treats every closed F in the paired program. [Lemma 32.3](four.pdf#page=81) bounds earlier lengths using a repeated tree of calls. [Lemma 32.5](four.pdf#page=83) controls substitutions and [Lemma 32.6](four.pdf#page=84) recovers a second exit. [Lemma 32.7](four.pdf#page=85) controls successive changes. [Corollary 32.8](four.pdf#page=87) reduces the test to one letter. [Proof and scope](../research/claims/C087.md)

[Lean comparison for different representatives](../weak/MaskShift.lean#L75-L81) · [Count bound](../weak/MaskCount.lean#L94-L109) · [Statement and controls](../research/claims/C088.md) · [Verification](four.pdf#page=131) · [Replay](../results/mask-shift.log). Finding the two displays and deriving small counts at unbounded lengths are paper arguments.

[Theorem 33.1](four.pdf#page=88) requires two returning choices still inequivalent on all fresh lists if none responds. [The stopped calculation](four.pdf#page=90) keeps track of every prefix. [Lemma 33.8](four.pdf#page=93) gives a bound for every argument, including those never consumed. [Exits and descent](four.pdf#page=94) · [Proof and scope](../research/claims/C089.md)

[Lean verification](four.pdf#page=131) covers the [order argument](../weak/Directed.lean#L30-L73), the [uniform bound](../weak/DirectedPath.lean#L97-L102) and the [finite table](../weak/DirectedTable.lean#L44-L66). The term-level hypotheses and switch applications are on paper. [Statement and controls](../research/claims/C090.md) · [Replay](../results/directed.log)

[Theorem 34.1](four.pdf#page=97) allows a response through later inputs. The proof protects the subprogram receiving the data. [Corollary 34.2](four.pdf#page=99) fixes the first possible response at any position after the first. On a promise this gives the halting degree. [Scope and example](../research/claims/C091.md). The result is on paper.

[Theorem 35.2](four.pdf#page=101) treats an exact projection when all rivals either respond or go dark by that length. Losing the last maximal singleton of the selected variable suffices. [The two corollaries](four.pdf#page=103) cover two projections and [a fixed eraser](four.pdf#page=104). [Proof and limits](../research/claims/C092.md) · [Lean statement](../research/claims/C093.md) · [Verification](four.pdf#page=131) · [Replay](../results/selector.log)

[Theorem 36.2](four.pdf#page=105) excludes generation against competitors that go dark before the first response when each returned operand either never responds or responds on a later, last input, with a finite tree. [Example 36.3](four.pdf#page=105) works at all heights. [Corollary 36.8](four.pdf#page=110) gives the halting degree under a fixed-eraser promise. [One stage](../research/claims/C094.md) · [Finite trees](../research/claims/C096.md) · [Selected prefix in Lean](../research/claims/C095.md) · [Verification](four.pdf#page=132) · [Replay](../results/selected.log)

[Theorem 37.1](four.pdf#page=110) permits repeated calls on the same last input. [Corollary 37.6](four.pdf#page=113) gives an exact halting-degree promise against Kᵐ Ω. Look for a call to one of the first m inputs in a finite tree whose other responses use the most recent input. [Two similar programs with opposite answers](four.pdf#page=114) · [Proof and limits](../research/claims/C097.md) · [Finite checks](../experiments/records/E097.md) · [Verification](four.pdf#page=132)

[Theorem 38.2](four.pdf#page=115) allows any earlier public input to answer. Start at the first possible answer and inspect its actual arguments. With a fixed eraser, generation in this finite class is equivalent to finding a private head. [Proof](../research/claims/C098.md) · [Lean lemma on later names](../research/claims/C099.md) · [Finite checks](../experiments/records/E098.md) · [Verification](four.pdf#page=132)

[Theorem 39.2](four.pdf#page=120) excludes some infinite trees using a finite list of equations. Every answer needs a new input and uses the last of them. The next state can carry a selection of past inputs. [Corollary 39.5](four.pdf#page=123) distinguishes a decision on two finite certificates from the halting degree when arbitrary nonresponse is allowed. [Argument and limits](../research/claims/C100.md) · [Verification](four.pdf#page=132)

[Theorem 40.2](four.pdf#page=124) gives a different obstruction for infinite trees. It permits a growing parameter and does not require a finite graph. [Example 40.3](four.pdf#page=125) changes v to K v at each call. [Theorem 40.6](four.pdf#page=127) proves the halting degree on one infinite chain where the delays and branching are fixed in advance. [Proof and limits](../research/claims/C101.md) · [Verification scope](four.pdf#page=132)

### Selected formal proofs

- [Applied-variable test](../weak/Carrier.lean#L135-L202) and [the example saving a live call](../weak/SavedResult.lean#L18-L34), including [halting hardness when the test fails](../weak/SavedResult.lean#L65-L72)
- [Recovering stored data](../weak/Filtered.lean#L221-L227) and [the finite threshold for iteration](../weak/Period.lean#L76-L127)
- [Reconstruction from a bare response](../weak/SelectorChain.lean#L82-L102) and [restoration from a shorter suffix](../weak/SelectorRestore.lean#L54-L60)
