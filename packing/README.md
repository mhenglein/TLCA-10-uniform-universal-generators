# Four symbols suffice for the third jump

**Theorem.** For finite lists of combinator rules on four symbols, existence of a uniform generator is Σ⁰₃-complete under computable many-one reductions. This holds for one hole, for any positive number of identical holes chosen with the witness, and for each prescribed positive count. Checking a supplied pair is Π⁰₂-complete. The respective Turing degrees are 0‴ and 0″.

The lower bounds use arities 1, 2, 2 and 5. No rule uses a parameter twice. An empty rule list is allowed. **We choose the four rows freely.** This leaves open the degree when three specific rows are S, K and I. [Statman’s question](https://tlca.di.unito.it/opltlca/problem10.pdf) concerns the standard calculi. [Peng, Theorem 1.3](https://hexagonmath.org/pdf/2612.01327v1#page=2) settled those. Our starting point is the [printer proof](../degree/degree.pdf) with many more symbols.

**Problem.** Terms are finite binary application trees with symbol or variable leaves. Application associates left. A closed term has no variables. A rule f x₁ … xₙ → r substitutes arguments for distinct parameters in r. Any occurrence may contract at any time. A fresh choice is made at each contraction. We ask for X and a fixed pattern C such that X →* C[t] for every closed t, by zero or more forward steps. The result must contain t literally, including any redexes. Open sources and fixed parts are allowed. All holes receive t. A proper application can always be required by adding a fixed sibling.

**Idea.** Print the tree first. Each operation leaves one token. To hide the tokens a program must make enough signals on a single input, recorded visibly beside the result. Only one symbol besides the printer, a marker and K is available. We use it both to compute and to fetch program instructions. The danger is that reductions inside an instruction could lose tokens before it runs. We record the finite history of each occurrence, then finish two computations to the same normal form.

**Input problem.** A finite deterministic program uses two binary stacks. Instructions swap, push, pop with branches for empty and the two bits, or signal without changing either stack. Input i gives i zeros on the active stack and the other empty. An input is productive if its finite runs have unbounded signal counts. Existence of a productive input is Σ⁰₃-hard. Productivity at zero is Π⁰₂-hard. Section 4 recalls why.

[Decision predicates](../weak/Choice.lean#L8-L50) · [Original controller argument](../degree/details.pdf) · [Hierarchy theorem](https://math.berkeley.edu/~marks/notes/computability_notes_v1.pdf#page=68)

---

## 2. The four rows and their finite code

The alphabet is B, K, E, U in that order. B has arity one and no rule. K x y → x. Section 3 lists the six E rules. Use exactly two U rules, one for each of R₀ and R₁ defined below. F = B K is permanent at every arity.

    U t l g b c → t R₀ (l c) (g b) K       |       t R₁ (l c) (g b) K
    I = U (K K) K K K       J = U (K (K K)) K       P = U (K J) I I

Substitute and discard the library via K. Then I x →* x and J g b c →* K K (K c) (g b) K →* g b. Thus P w f →* J (I f) (I w) K →* f w. The fixed parts of P w are normal and the outer U lacks its fifth argument.

**Compiler.** All other names below are abbreviations. Expand λ by eliminating the last parameter first. Set [x]x = I and [x]a = K a if x is absent. For x in a and absent from f use

    [x](f a) = U (K (J (J f))) ([x]a) K K
    [x](a f) = U (K J) ([x]a) (K f) K.

Applied to z, the first reduces to f (([x]a) z), the second to (([x]a) z) f. By induction these give literal substitution, also after instantiating the other parameters. They do no work in f or z. Every administrative use of U drops its library. A closed subterm F remains intact.

**Library.** Number the states from 1 to n and let s be the start. For 0 ≤ j ≤ n define the closed terms below, before constructing any handlers.

    pj = λx₀ … xₙ. xj       Lj = U (λv a b c. v pj) K K K K       A = L0       Qj = Lj

Use N = λe f g. e, Z = λr e f g. f r, O = λr e f g. g r and V = K I. Set T0 = Z, T1 = O. For each state q its handler hq is λr l w. body, from this list.

    swap j ↦ Qj l r w         push b,j ↦ Qj (Tb r) l w
    pop e,f,g ↦ r (Qe N) Qf Qg l w        signal j ↦ w (Qj r l)

The two chooser handlers are a₀ = λw r. F (A w (Z r)) and a₁ = λw r. Qs r N w. Set Rᵢ = λz. z aᵢ h₁ … hₙ. No Lj contains a library, so these formulas terminate. Choosing rule i gives Lj →* Rᵢ pj and selects slot j, starting at zero.

[Lean compiler](../weak/Pack.lean) · [Executable tables](compiler.py) · [Stack convention](../degree/details.pdf)

---

## 3. Printing and recording a finite path

Here are all remaining rules. For each a in B, K, E, U take one copy of the first rule. Use one copy of each other rule. Only w and y are parameters.

    E w y → E (P w) (Cell a y)      E w y → E (P w) (y Join)
    E w y → F (A w N) (y Top)

Use Cell = λa y f. f a y, Take = λa b y. Cell (b a) y, Join = λa y. y (Take a), and Top = λa y. a. These are finite closed terms by Section 2.

**Print.** Start with X = E V I. Put any tree t on any stack by induction. Push an atom. For an application, print the left child, then the right child, then join. For example, push B, push E and join. The top is obtained as follows.

    Cell E (Cell B I) Join →* Join E (Cell B I) →* Cell B I (Take E) →* Cell (B E) I

Finish to get F (A (P³ V) N) (B E). Selecting a₀ twice surrounds the chooser by two F frames. Selecting a₁ starts the program on input 2. Four signals suffice. In general m operations need m+1 signals. Each signal applies the current counter to the next state with both stacks supplied. P passes its tail, and V returns I. For productive i we obtain F (Fⁱ I) t. Copies yield every prescribed multiplicity. No reduction inside t is needed.

**Guard lemma.** Let L count all leaves except B, including variables. Fix k and suppose every input i ≤ k has at most b signals. For every term v, even an open term or an active printer, we claim

    A (Pᵈ v) N →* g       and       L(g) ≤ k       imply       d ≤ b+k.

**Record the path.** Give distinct labels to the initial U and E leaves. At each step preserve the labels of surviving argument leaves. No rule copies an argument. For a contracted U or E, record the chosen body with fresh labels on its literal U and E leaves. In particular each new lookup gets its own label. Record no choices for K. Each label fires at most once. Its children were born strictly later, so this finite construction gives a forest of records. It also covers erased subtrees and contractions inside v.

[Raw rule replays](check.py) · [Recorded examples](../results/packing.log) · [Earlier printer](../degree/degree.pdf)

---

## 4. Why the record bounds every path

Give each recorded label its single recorded rule. Unused E labels are inert. For every unused U label use the displayed U rule with a new inert atom in place of Rᵢ. Tag the K of the outer K J in each initial P layer and the K of F in every recorded increment handler. Tags distinguish occurrences but do not change the K rule. These decorations lift the original path step by step, since each fired label has its prescribed body and no step tests argument labels.

**Unique final form.** Count at each live U or E the size of its finite record tree, counting an unused label as one node. Sum these counts. Each U or E step strictly decreases this sum, replacing its root by at most its children. A K step cannot increase the sum and shortens the term. Thus every path terminates, first comparing sums, then sizes. Two steps at the same position agree. Disjoint steps commute. A nested step must be inside an argument since every shorter head prefix is unsaturated. Take it after the outer step if it survives. Otherwise both orders already agree. These local joins give unique normal forms by induction on the decreasing pair, including the tags.

At the decorated g no fired label is left. The remaining rules can introduce no tagged K. Therefore the common normal form has at most L(g) tags. A tag lost on the given path cannot be recreated later.

**Count tags a second way.** From the same decorated source perform just the substitutions of Sections 2 and 3. The compiler ignores arbitrary labels on its administrative U leaves. A recorded lookup selects its actual handler with all its internal labels. A default lookup gives an inert atom applied to pj and the pending arguments. Only finitely many lookups can succeed.

After i increments there are i tagged frames around A (Pᵈ v) (Zⁱ N). Each survives arbitrary further steps. Thus i ≤ k. A default chooser retains the counter. Otherwise the start runs on this input. After h signals, while h < d, the counter is exactly the last d−h original layers on v. Swap and push leave it alone. Pop selects a destination on canonical data before receiving the counter. This includes the empty case Qe N. Even a default destination retains the counter as an argument. Only a signal uses a layer, consuming its outer U and passing the untouched tail.

If d > b, no more than b signals are possible. A default is reached before exhausting the counter. Finish normalizing. Its remaining prefixes are underapplied and their fixed code is normal. Thus at least d−b original tags survive. This proves the lemma. We made no assumption about how the given path was scheduled.

[Earlier guard for the larger alphabet](../weak/RowGuard.lean) · [Finite-history argument](../research/approaches/A034.md)

---

## 5. Excluding every forged source

Fix k,b as above and set D = 1+b+k. Write M(t) for the number of B leaves. Allow cost n for t by exactly the following inductive clauses. Costs and depths are natural numbers. Here i and j are costs of w and y respectively.

**Basic clauses.** A leaf costs one if B and zero otherwise. The application w y can cost i+j. In addition F = B K can cost zero.

**Discounts.** For i+j ≤ n+d allow cost n in two more cases. At E w y require w = Pᵈ v for some v. At F w y require A (Pᵈ v) N →* w for some v. There is no eligibility test on y or v.

**Preservation.** After a step there is a possible cost at most the previous one. Induct on the cost derivation. An ordinary application clause handles an internal step by induction. Under either discount the fixed prefix has no steps and the side condition persists. Every reduction within Pᵈ v stays in v. Guard reachability is transitive. F itself is normal.

At an E contraction with ordinary application cost, its proper prefix E w can have only ordinary application cost. Use the discount with d = 0. Under that discount or any other, a push adds at most one to the stack cost. A join adds zero. Each puts one more layer on w at no cost and increases d by one. Finish gives the new guard A w N at cost i since A and N contain no B. The second argument y Top keeps cost j. Transfer the discount at depth d to the result.

At a K or U contraction, each proper function prefix uses plain addition. The cost includes every argument’s cost. Each argument occurs at most once in the body. Fresh syntax costs zero, using the F clause at each literal B K. This includes both libraries. Rebuild by plain addition, keeping any cheaper costs already inside surviving arguments. No condition on the source or on forged control states was used.

**Estimate.** For L(t) ≤ k and any cost n, induction gives M(t) ≤ n + D L(t). Basic addition is immediate. Even an F assembled from unrelated parts can cost zero because its K contributes one to L. In a discounted clause both arguments meet the induction bound. At E, d ≤ L(w) ≤ k. At F, d ≤ b+k by the guard lemma. The head contributes one nonmarker in either case. This covers both the discount and at most one extra B, since 1+d ≤ D.

[Earlier cost argument](../degree/degree.pdf) · [Larger-alphabet cost induction](../weak/RowCost.lean)

---

## 6. The contradiction and the degree

Suppose no input is productive. For an alleged witness X,C take k to be the number of nonmarkers in the fixed parts of C. The finitely many inputs up to k have a common finite signal bound b. Use targets made of arbitrarily many B leaves and no other symbol. At C[t] we have L = k and at least as many B leaves as t. Yet X starts with cost M(X), so M(C[t]) ≤ M(X)+D k, a contradiction. This proof works for any positive hole count and open witnesses.

**Completeness.** For a Σ⁰₃ predicate ∃i ∀j ∃s R(e,i,j,s) with decidable R, on input i search in order for witnesses for j = 0,1,… . Signal once per success. For a Π⁰₂ predicate ignore i. Encode the fixed parameter e in the finite control. A tape is simulated by two stacks using fixed-width binary blocks as in the [finite compiler lemma](../degree/details.pdf). Replace a pad by successive pushes. Use no pad when the input is already on the stack. The resulting finite control, selectors, handlers and four rows are computable from e. For the pair test supply X and F I □, choosing zero increments. Failure in the Π⁰₂ reduction leaves no productive input.

Conversely, guess a finite source and pattern, then require for each closed target a checkable finite path. For a supplied pair omit the guess. These give the claimed upper bounds by the [arithmetical hierarchy](https://math.berkeley.edu/~marks/notes/computability_notes_v1.pdf#page=69).

**Nonempty rows.** If at least one rule per symbol is required, add B x → B x. Delete these identity steps from any path before applying the proof. All reachability statements are unchanged.

**Verification.** The [Lean module](../weak/Pack.lean) proves literal substitution, token handling and lookup for arbitrary finite libraries with one varying slot. The [earlier formal reduction](../weak/RowResult.lean) uses a larger alphabet. The four-letter history argument, cost induction and computability reduction here are ordinary mathematics. The [table compiler](compiler.py) and [checks](check.py) use the actual four rows for five sample paths. These checks include a target that is itself an active printer and a recursive call inside a library about to be discarded. Run python3 -B packing/check.py from the repository root.

**Limit.** This proves an upper bound of four on the alphabet size needed for hardness. It does not determine the minimum. The K and U rows compute without copying. The ordinary S rule copies one argument, so the finite histories used here would require a different argument for the SKI switch.

[Earlier degree paper](../degree/degree.pdf) · [Source notes](../sources/README.md) · [Original problem](https://tlca.di.unito.it/opltlca/problem10.pdf)
