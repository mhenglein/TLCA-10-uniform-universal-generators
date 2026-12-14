# Two commands suffice for the restricted gates

[Issue 109](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/109) · [Question 28](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/28). Ordinary proof with a [checked machine reduction](../weak/TerminalResult.lean). The input is a single closed ordinary SKI term M. Z can choose M K or M (K I), immediately or when given a first argument. Applications associate to the left. In [x]t use S on each displayed application, I for x, and K applied to any other atom. Named constant programs in a bracket may be taken as atoms. Multiple brackets abstract the rightmost variable first. An ordinary path uses only SKI contractions. A mixed path may also choose at Z. Both allow steps anywhere in the tree.

**Theorem.** For each gate arity the following predicate of M is Σ⁰₃-complete under computable many-one reductions.

    ∃ source X ∃ pattern C with a hole ∀ closed four-symbol terms t
        ∃ finite reduction from X to the literal C[t].

The same reduction works for exactly one hole, any prescribed positive number of identical holes, or an arbitrary positive count chosen with C. It uses **one fixed closed source**. The pattern can depend on the successful row of the arithmetic predicate and has closed fixed parts and an application at the root. The negative case allows arbitrary open sources and fixed parts, even the bare hole.

Testing a supplied pair is Π⁰₂-complete. For each count both source and pattern can be fixed with only M varying. See §8 for this corollary and [C104](../research/claims/C104.md) for another restriction with M fixed.

The construction gives both branches the same observable response. On inputs x,c each calls c with two arguments. The second branch supplies two copies of itself. The first supplies two new states, storing x applied to the previous data and changing a separate ordinary calculation by one of **two** fixed instructions. One counts, the other checks the count. The generator can choose to continue for exactly n rounds and perform the check only in the copy displaying the answer. Conversely, if no row works, only bounded word lengths can reach any one fixed literal observation with zero or one input supplied to a state. The main point is to prove this even for a reduction that stops **before** the public call finishes.

## 1. A total function with a repeated value

As in [C023](../research/claims/C023.md), fix a Σ⁰₃-complete predicate

    ∃j ∀k ∃s R(e,j,k,s)

with R decidable. Fix a computable bijection n ↔ (j,k,a) with computable inverse. Call the triple valid at e when a is the least bound such that

    ∀i ≤ k ∃s ≤ a R(e,j,i,s).

Validity is decidable by finite search. Define g_e(n) = j at a valid triple and g_e(n) = n otherwise. This total computable function has an infinite fibre exactly on the given predicate. A successful j has a valid code for every k. If a row fails, one failed i excludes every k ≥ i and there is at most one valid code for each smaller k. Each value has at most one additional preimage from invalid codes.

Write N_n for the unary stack with n copies of one symbol, V for push, and Kⁿ S for n nested unary K applications to S. Take an effective closed ordinary program F_e with

    F_e N_n →* K^{g_e(n)} S.

Also use a closed reader J, independent of e, with J N_n reaching the kth literal closed four-letter tree of the stream (starting with k = 0) when n codes (j,k,a). The reader may contain inert Z as data. Only F_e occurs in the ordinary input program. These are the ordinary finite computations of [C070](../research/claims/C070.md) with different output folds. Specifically run a two-stack machine on the unary input, output the computed value on a unary stack, then fold it with base S and constructor K for F_e. For J output k, fold using the initial stream state and successor of [C057](../research/claims/C057.md), then apply the stream reader. The fold branches on empty or cons and calls itself only on the tail. Use bracket substitution throughout, reducing a copy only when needed. No reduction of a data leaf Z is necessary. We require existence of these forward paths only. Every closed tree occurs, including Z itself and trees containing redexes.

Here are details of uniformity. One can pair by (u,v) ↦ 2ᵘ(2v+1)−1 twice. Decode by counting factors of two. Fix a decision machine for R. A machine with e written into its finite initialization performs the bounded loops defining g_e and writes its answer in unary. Another fixed machine computes the middle coordinate. Use a tape machine with input and output in unary and a delimited output block. Simulate the current cell and right side on the second stack and the reversed left side on the first, using finite control for the symbol being transferred. Empty space reads as blank. Tape symbols can use fixed-length binary blocks with two further stack symbols reserved for unary data and a delimiter. At entry transfer the input to the first stack, then put its coded symbols back. At exit position the head at the first output symbol, empty the left stack and move the unary output to it up to the delimiter. Swap so it becomes the right stack. This uses only push, pop with an empty case and swap. See the [two-stack simulation](https://www.cs.cornell.edu/courses/cs4820/2025fa/handouts/turingm.pdf#page=12) and [earlier compiler](../choice/choice.pdf).

[TerminalMachine](../weak/TerminalMachine.lean) implements the finite instruction table by ordinary SKI. At halt it returns the right stack. It checks both folds, including passage from [the stream traversal](../weak/CarrierStream.lean) to the required number of actual successor applications. The formal statements take the two machine output specifications as hypotheses. The tape programming and effective translation of a fixed decidable predicate into finite controls are ordinary computability arguments.

## 2. An ordinary calculation indexed by a binary word

Put δ = S I I and Ω = δ δ. Take ordinary closed terms

    Y   = [r,f,n,c] c r f n
    C₀  = [r,f,n] r r f (V n)
    C₁  = [r,f,n] Ω (f n)
    D_b = [u] u C_b                         (b = 0,1)
    W_ε = Y Y F_e N₀
    W_{sb} = D_b W_s.

All dependence on e enters through W_ε. For any binary word s these are literal unreduced applications. The following ordinary paths follow by substitution.

    W_{0ⁿ}               →* Y Y F_e N_n
    W_{0ⁿ1b₁…b_l}        →* Ω (K^{g_e(n)} S) C_{b₁} … C_{b_l}.

In the second line first perform the single check. All later commands are merely applied to its result. This line covers every word with at least one 1.

**Finiteness on a negative instance.** If every fibre of g_e is finite, each ordinary conversion class contains only finitely many of the indexed W_s, counting indices. In particular, only bounded lengths can reach a member of any fixed finite set.

For the all-zero words apply [r,f,n] n and fold the stack to Kⁿ S. Distinct normal forms cannot join. For the other words every reduct of Ω has form L_i L_j where L_i is i applications of I around δ. Steps in either child shorten these chains and the root step at i = 0 gives L_{j+1} L_{j+1}. Thus every such reduct has an active head. No further operand can be consumed across the boundary of Ω. Compare two displayed results by stripping their last operands at a common reduct, using ordinary confluence. At unequal suffix lengths this would eventually identify a payload Kᵐ S with a reduct of a command C_b. Each command is a partial S with precisely two operands under every reduction, which excludes this. At equal lengths the normal first operands force equal values of g_e. Only finitely many n give that value and at fixed length only finitely many binary suffixes are available. This proves the assertion separately in each of the two cases and hence for their union.

Conversely a successful j gives the single literal exit Ω (Kʲ S) on the words 0ⁿ1 for the valid codes of that row. There is one for every k. This use of two commands is essential to the argument. [C075](../research/claims/C075.md) concerns a repeated output of successive iterates of one map. Here the successful words can all be incomparable in the prefix order.

## 3. Two ordinary branches

Keep D₀,D₁ as separate parameters to the fixed program d. For the reset use h. The letters below denoting ordinary programs are abbreviations.

    d = [r,f,g,w,q,x,c] c (r r f g (f w) (x q)) (r r f g (g w) (x q))
    H = d d D₀ D₁
    A = H W_ε N₀
    h = [r,x,c] c (r r) (r r)
    B = h h.

For arbitrary inputs we have ordinary paths

    H W_s q x c  →*  c (H W_{s0} (x q)) (H W_{s1} (x q))
    B x c        →*  c B B.

Put E f a = S f (K a) and take the closed ordinary input

    M = E (E I A) B.

Thus M u →* u A B, so M K →* A and M (K I) →* B. Below we keep the selector wrappers in the actual terms throughout the negative proof. Every unary choice step is also a nullary choice under the application, so it suffices to prove exclusion for the nullary version.

### Positive instance

Take the single closed source T T Z, with

    T = [r,y] K (r r (y V K)) (y J (K I)).

Let Y₀′ = Z and Y_{n+1}′ = Y_n′ V K. At stage T T Y_n′ the displayed K has operands T T Y_{n+1}′ and Y_n′ J (K I). Contract K to continue, or keep this exact application and resolve the two copies independently. In the first operand use B. After all n+1 pairs of inputs it resets to B. In the second use A. Each of the first n choices of child is by K, so this gives the first child and updates the writable slot by V. The final pair uses J and K I. It takes the second child. The source therefore reaches

    K (T T B) (H W_{0ⁿ1} (J N_n)).

Given a successful row j and any desired closed tree t, take a position k for t in the stream and the valid n for (j,k). This gives the literal output

    K (T T B) (H (Ω (Kʲ S)) t).

The context is fixed by j before t is requested. The source is independent even of j. Both choices already have an operand, including when n = 0. Use the repetition argument of [C033](../research/claims/C033.md). All data occurrences of Z, including in the fixed part, may be left unchosen.

## 4. The unreduced operands of each answer

The negative proof must handle inputs and choices quite different from the intended computation. We use two elementary facts about reductions.

* **Head factorization.** A finite path to any given result can be taken as head steps and then separate reductions in the arguments of the final spine. The head steps contract the shortest redex prefix, possibly the nullary choice at Z, and may stop while further steps are possible. This applies also if some letters have no rule. Here is a proof. Induct on path length. Factor the tail after one step, and mark that first redex with its chosen contraction on the original side. Follow the factored head segment maintaining disjoint marks whose contraction gives the other run. Before each paired step, and again at the end, fire any marks on the head. Consecutive such firings only decrease the mark count. Outside them the marks are in operands. No marked redex can be a proper partial primitive prefix. Take the paired step with the given choice if needed, carrying, dropping or copying the marks in the arguments. This realizes one copy of a choice in each surviving residual where required. At the end the remaining marked steps and subsequent reductions are in the operands. This is a factorization of a specified path. It makes no assumption that choices on later copies agree.
* **Commutation.** Treat Z as an inert name on the ordinary side. If X →* U ordinarily and X →* t by a mixed path, there is a common result reached by mixed steps from U and **ordinary** steps from t. Commute one ordinary step past a disjoint round of mixed steps. At a common redex both sides must perform the same ordinary rule. Nested steps are in operands and are carried to their surviving copies. A Z redex has no interior. The residuals in each direction are disjoint. The same proof for two rounds, followed by iteration, gives the assertion. Only ordinary reduction is confluent here. [TerminalFactor](../weak/TerminalFactor.lean) checks both facts using disjoint developments.

Use fresh formal inputs x,c at each round. Retain the earlier ones as parameters even if they have become unused. Define Q_ε = N₀ and Q_{sb} = x Q_s for the corresponding x.

### Raw terms

Set U_ε = M K. Define U_{s0},U_{s1} to be the **literal** operands of the deterministic head answer

    U_s x c  →*_head  c U_{s0} U_{s1}.

No steps are taken inside the operands after the head becomes c. We prove inductively that the construction is defined at every word and that

    U_s →*_ordinary H W_s Q_s.

This holds at the start by the first selector path. Given it for s, first append x. The bracket computation on the right gives a partial S with two operands. Without x we also have a partial S, by stopping at the two remaining brackets on x,c. Thus for either number of inputs the head calculation reaches such a partial S by ordinary head factorization. These calculations are on formal terms. Substitution of arbitrary actual inputs preserves every prescribed ordinary head step, even if the inputs have active heads or contain Z.

For the induction step we need more detail on the one-input calculation.

1. In the bracket on c the second child has the form

       S (S a (S b (K W_s))) r

   for certain terms a,b,r. Indeed, bracket the application of the controller to g w and then x q, and substitute for r,f,g,w,q,x in the original body after abstracting c. In the displayed shape b is K D₁ and the last operand is S (K x) (K Q_s). All ancestors of W_s here and in the surrounding bracket are partial S or K heads. The address is independent of s. [TerminalProgram](../weak/TerminalProgram.lean) gives the exact calculation.

2. The last ordinary bracket on c is precisely

       S (S I L₀) L₁,

   where L_b is the bracket on c of the appropriate child in the body of d, instantiated with all the other parameters. Its root and the two partial heads on the path to I cannot be contracted. Consequently ordinary head factorization, first on U_s x, then on the first operand and then on its first operand, gives

       U_s x →*_head S a b         a →*_head S e′ f        e′ →*_head I
       b →*_ordinary L₁             f →*_ordinary L₀.

   In particular the rest of the head path is exactly

       S a b c → a c (b c) →*_head S e′ f c (b c)
               → e′ c (f c) (b c) →*_head I c (f c) (b c)
               → c (f c) (b c).

   Thus the current c is a **separate spine operand at every stop before the answer** once it has been supplied. After the first displayed S step, b c is a separate, untouched last operand of this call. Both f c and b c reduce by the two child brackets to their required stages, proving the induction for s0 and s1 respectively. Any further exterior suffix is untouched throughout the head segment. Subsequent reductions in operands can of course change c. [Raw templates](../weak/TerminalRaw.lean) · [All interruptions](../weak/TerminalCall.lean).

### Extracting the ordinary state

Assume now that e is a negative instance. Whenever a concrete instance of U_s or U_s x reaches one of a fixed finite list of trees, the length of s is bounded uniformly over the substituted inputs.

For U_s x take the ordinary path to the last bracket and commute it past the mixed path to a fixed endpoint t. The common result is an **ordinary reduct of t**. Coming from the bracket, at the protected address it has an ordinary reduct of W_s. This follows because all partial ancestors persist, W_s is closed ordinary and choices elsewhere cannot enter it. For any two paths with endpoint t, join these two ordinary reducts of t by ordinary confluence. The two states now have a common reduct at the protected address, and so belong to the same conversion class. Section 2 bounds the word lengths. For U_s alone append I on both sides and apply the result to t I. Take a maximum over the finite list of endpoints. This argument places no limit on the length of the ordinary paths.

Also, neither U_s nor U_s x can reach K or a chain Kⁿ S. Each of these normal forms conflicts with the partial S with two operands obtained by the same commutation argument. [TerminalExtract](../weak/TerminalExtract.lean).

## 5. Projecting switches to the ordinary reset

Use decorated expressions. In addition to ordinary application, free names, SKI and Z allow a record for U_s with a list of 2|s| earlier decorated inputs in chronological order. All expressions and lists are finite. Its actual reading is U_s on the actual earlier inputs and its projection is just B, ignoring the list. At a plain Z the actual reading is Z and the projection is M (K I). Use the identity at ordinary leaves and application on both sides. Write |E| and πE for these readings. There is no record for a chosen reset.

Given a factored actual path to a prescribed result, follow its head segment between decorated states as follows.

1. For an ordinary head step carry out the contraction with its decorated operands. At a choice of M K replace Z by the empty-history record. Its actual term is M K and its projection B is reached from M (K I). At a choice of M (K I) replace Z by that ordinary tree, leaving projection unchanged. If the segment ends at a plain leaf head, including an unchosen Z, stop structurally with its current operands.
2. At a record take k = 0, 1 or 2 according to the number of available **exterior** operands, capping at two. With two, the deterministic steps to the answer in §4 are forced for as long as the segment continues. Upon completing them replace the call by its decorated c applied to the two child records, each saving the earlier list extended by the decorated x,c in order. Keep any remaining suffix. Projection agrees by the ordinary path

       B (πx) (πc) →* (πc) B B.

   Do this also when the segment ends exactly upon exposing c. With fewer inputs follow the forced ordinary head steps while the segment continues. At these lengths no old variable can be exposed, by the ordinary path to the partial bracket.
3. If the segment ends at the record before a complete answer, call it a **premature stop**, including k = 0 or 1. The actual tip is an ordinary primitive. The stopped expression is a fixed intermediate ordinary template on the old and supplied inputs followed by the untouched suffix. The template is determined by the word, the supplied length and the stopping point of the deterministic head path. Expand it on the decorated inputs when a structural root is needed. We make no assertion that the projected reset reduces to this expansion.

Each completed record spends an actual step, in particular the S step consuming c. At shorter lengths the deterministic path to the idle head is finite by ordinary head factorization. These instructions therefore terminate. At all boundaries between instructions the projections reduce from the entering projection. Choices are only made at an actual Z head. This permits independent choices when an ordinary head step has copied an operand, and when the same inputs are kept by different children.

**Fixed exits.** For every fixed actual result t, all πE for which |E| reaches t have ordinary exits in a fixed finite set. This assertion is uniform over all words and histories. Induct on the size of t. At a structural stop apply the induction hypothesis to the operands, since their separate actual reductions reach proper subtrees of t. The head has a fixed projection. At a premature stop with zero or one operand use B or B (πx). The latter reaches the same partial bracket on c for every x because x is absent from the body of h. With two supplied operands, c is still a separate spine argument by §4, even if it has been copied elsewhere. It and each exterior suffix argument therefore reach proper subtrees of t. Their number is bounded by the spine length of t. Use the induction hypothesis on them and the displayed reset path. No exit of πx or of any older input is required. Prepend the ordinary paths between instruction boundaries.

**Literal chains.** If |E| reaches K or Kⁿ S, πE reaches exactly that term. Induct on the requested tree. At a structural stop the head must be the indicated literal primitive, and any child is handled by induction. A premature stop with fewer than two inputs is impossible by the last assertion of §4. With both inputs it is impossible because a further primitive step is enabled while the required head is idle. Independent operand reductions do not change that head or its argument count.

## 6. Bounding a premature stop at the requested observation

Consider an actual endpoint of the form L[μ_n] where L is any one of a fixed finite set of one-hole contexts, including the empty one, and

    μ_n = K K (Kⁿ S).

A subtree of such an endpoint either has a fixed shape, contains the entire marker and can collapse it to K to get a fixed shape, or lies strictly within the marker. In that last case the possibilities are the fixed prefix K K, the atom K and chains Kⁱ S. This observation includes initial prefixes of the spine, since each is a subtree. Here and below fixed shapes range over finite sets of literal trees with any free names retained.

**Claim.** At the premature stop in the head instructions for such an endpoint, the length of the word s is bounded uniformly in n, the initial decoration and the history.

* For k = 0 or 1 the whole actual record with its k operands reaches the given endpoint. Collapse the marker separately and use the extraction in §4.
* For k = 2 before the S step consuming c, strip the suffix starting with that untouched c. We have followed head steps of U_s x. The separate operand reductions after stopping show that this very prefix reaches a spine prefix of the endpoint. For example even if x has not yet been consumed, it is included in that prefix. If the prefix contains the whole marker collapse it there. Inside the marker, K K is fixed and K and all Kⁱ S are excluded by §4. Thus we have a finite set of exits for the instance of U_s x.
* For k = 2 after that S step, the single operand b c in §4 is a concrete instance of U_{s1}. It is still an argument until completion. It reaches an endpoint subtree by the separate operand reductions. Again any whole marker can be collapsed **inside** that subtree. The same list of proper subtrees applies. Apply extraction to s1.

This covers a marker on the function side of several applications as well as one inside an operand. We did not assume that collapsing a marker always leaves the interrupted head path unchanged.

## 7. Descent from an arbitrary source

Use the ordinary [simultaneous source bound C067](../research/claims/C067.md) at depth zero. We recall exactly what is needed. At a uniform source bound and with exits in a fixed finite pool, every prefix and every individual spine argument has a common source bound independent of the spine length. A source bound persists under ordinary forward reduction. A fixed finite expression on terms of bounded source has bounded source. Only finitely many ordinary conversion classes have a given source bound. These are ordinary SKI statements, allowing inert names. All applications of them below are on projected terms.

Suppose one source reaches the requested pattern for every t. Retain one marker by contracting the other copies to K. Follow the path of this one hole. Keep the following bounds at the entering decorated term E at each depth.

* Its projection has bounded source.
* In every record anywhere in E, including inside saved inputs, each saved input has projection of bounded source.

Initially the term is the actual source with no records, with its fixed projection. For one descent take a factored path to the current subcontext with the marker. At every boundary in §5 the projection is a reduct of the entering projection. The corresponding actual reading still reaches the requested result and hence the fixed subcontext with K by separately collapsing the marker. The fixed-exit assertion of §5 and C067 therefore give **one** bound on all prefixes and arguments of the projections at all those boundaries. At admission to a record the two new inputs are just such spine arguments. Child records inherit the earlier list and add those inputs. All other records are merely carried or copied. In particular the bound is taken from the common entering source and the fixed exits, independently of how many public calls occur. There is no recursion on word length in this estimate.

At a structural split take the function prefix omitting the last argument and that last argument. The same rule applies if there is an untouched exterior suffix on a stopped call. The prefix may include the whole call with its supplied operands. Retain its decoration as at entry to the last instruction. Both projections have the same bound just obtained. The actual prefix reaches the desired prefix by finishing the interrupted segment to the stopping point and performing the separate operand reductions. The last argument reduces separately.

If there is no exterior suffix and the split is **inside** an unfinished call, apply §6. Only finitely many initial templates U_s are now possible. Expand the current record using the decorated saved inputs, keeping nested records intact. Each saved input has its maintained bound and the newly supplied inputs have the simultaneous bound from the boundary just before this instruction. The projection of this expansion therefore has bounded source by finite application. Follow the ordinary template steps to the interruption in both readings. They preserve the projected source bound and only carry or copy nested records. At the stopped application the actual children still reach the requested children. In particular the actual application still reaches the fixed collapsed observation. Section 5 therefore gives the projected exit once again, this time for the **expanded** decoration. Apply C067 a second time to bound both projected children. There is no need for a reduction from the unexpanded reset to this application. This completes one descent. [TerminalDescent](../weak/TerminalDescent.lean) checks the two uses of the bound.

There are only finitely many such descents. At the marker itself do one more split, using its fixed exit K. The right child has a projection of uniformly bounded source reaching Kⁿ S literally by §5. These normal forms have distinct ordinary conversion classes, a contradiction. This excludes every generator on the negative instance, regardless of the program used in its source and the choices before or after copying.

## 8. Degree and quantifiers

Everything from e to the closed tree M is effective. Sections 1–7 give one reduction of a Σ⁰₃-complete predicate to both existence questions. For the upper bound existentially quantify a source and a fixed legal pattern, universally a closed target, then existentially a finite reduction with its addresses and choices. All verification after those guesses is decidable. This proves Σ⁰₃-completeness for each arity, with any of the positive count conventions above.

In fact the source T T Z can be fixed in the hardness proof, since V and J are independent of e. The existential quantifier over patterns is enough. All counts use this same source. To request exactly q copies in the positive case replace the single hole by the right-associated application of q holes and ask for the corresponding closed tuple as one target. On a negative instance all sources fail. [Terminal.sameSource](../weak/TerminalCandidate.lean) gives this stronger equivalence.

**Testing a supplied pair.** The outer existential quantifier is now absent, giving Π⁰₂. Take a Π⁰₂-complete predicate ∀k ∃s Q(e,k,s). Use R(e,j,k,s) exactly when j = 0 and Q(e,k,s). Only row 0 can work. Fix its pattern in §3. The controller H uses D₀ and D₁, which contain no F_e. Thus **both source and pattern are independent of e**, with only M varying. A positive instance supplies the required paths and a negative instance admits no pair whatsoever. This gives Π⁰₂-completeness for each arity and each positive count. [Terminal.testing](../weak/TerminalCandidate.lean) checks this reduction. Independently, [C104](../research/claims/C104.md) fixes M and a pattern and varies only the source.

By [strictness of the hierarchy](https://math.berkeley.edu/~marks/notes/computability_notes_v1.pdf#page=69) the general upper bound for either existence problem cannot be lowered to Π⁰₃ or any lower level. The two existence problems have the same many-one degree. Whether their answers coincide **on the same arbitrary M** remains open here.

## Verification boundary

[TerminalResult](../weak/TerminalResult.lean) and [TerminalCandidate](../weak/TerminalCandidate.lean) give the checked implications from two ordinary finite-machine specifications. In Lean the most recent command is at the front of a list. The notation here writes it on the right. The marker uses Kⁿ S exactly as in Peng's [weak syntax](https://github.com/Galuisss/double-fixed-points-and-uniform-universal-generators/blob/075d307f1acc50eb6585c66221867a56ddab7cd6/WeakCL/Syntax.lean#L111-L115). The coding of machines, hierarchy facts and interpretation of the equivalences as computable many-one reductions are ordinary mathematics. [Review and reproduction](../reviews/gates109.md) · [Audit output](../results/terminal.log) · [Finite checks](../experiments/records/E109.md).
