# Four symbols suffice for the third jump

**Theorem.** For finite lists of combinator rules on four symbols, existence of a uniform generator is Σ⁰₃-complete under computable many-one reductions. This holds for one hole, for any positive number of identical holes chosen with the witness, and for each prescribed positive count. Checking a supplied pair is Π⁰₂-complete. The respective Turing degrees are 0‴ and 0″.

The lower bounds use arities 1, 2, 2 and 5. No rule uses a parameter twice. An empty rule list is allowed. **We choose the four rows freely.** This leaves open the degree when three specific rows are S, K and I. [Statman’s question](https://tlca.di.unito.it/opltlca/problem10.pdf) concerns the standard calculi. [Peng, Theorem 1.3](https://hexagonmath.org/pdf/2612.01327v1#page=2) settled those. Our starting point is the [printer proof](../degree/README.md) with many more symbols.

**Problem.** Terms are finite binary application trees with symbol or variable leaves. Application associates left. A closed term has no variables. A rule f x₁ … xₙ → r substitutes arguments for distinct parameters in r. Any occurrence may contract at any time. A fresh choice is made at each contraction. We ask for X and a fixed pattern C such that X →* C[t] for every closed t, by zero or more forward steps. The result must contain t literally, including any redexes. Open sources and fixed parts are allowed. All holes receive t. A proper application can always be required by adding a fixed sibling.

**Idea.** Print the tree first. Each operation leaves one token. To hide the tokens a program must make enough signals on a single input, recorded visibly beside the result. Only one symbol besides the printer, a marker and K is available. We use it both to compute and to fetch program instructions. The danger is that reductions inside an instruction could lose tokens before it runs. We record the finite history of each occurrence, then finish two computations to the same normal form.

**Input problem.** A finite deterministic program uses two binary stacks. Instructions swap, push, pop with branches for empty and the two bits, or signal without changing either stack. Input i gives i zeros on the active stack and the other empty. An input is productive if its finite runs have unbounded signal counts. Existence of a productive input is Σ⁰₃-hard. Productivity at zero is Π⁰₂-hard. Section 4 recalls why.

[Decision predicates](../weak/Choice.lean#L8-L50) · [Original controller argument](../degree/details.md) · [Hierarchy theorem](https://math.berkeley.edu/~marks/notes/computability_notes_v1.pdf#page=68)

---

## 2. One symbol for all instructions

Use B with no rules, K x y → x, the printer E below and two rules for U. Each uses a different closed library R. Write F = B K. There is no rule at F, however many arguments it receives.

    U t l g b c → t R (l c) (g b) K
    I = U (K K) K K K       J = U (K (K K)) K       P = U (K J) I I

Direct substitution gives I x →* x, J g b c →* g b and P w f →* f w. In all three uses K drops R. Every displayed abbreviation expands into the four-letter syntax. Compile an affine expression, one using each bound variable at most once, from the innermost binder out. Set [x]x = I and [x]a = K a when x is absent. For x in a and absent from f use

    [x](f a) = U (K (J (J f))) ([x]a) K K
    [x](a f) = U (K J) ([x]a) (K f) K.

Applied to z, the first reduces to f (([x]a) z), the second to (([x]a) z) f. This proves literal substitution by induction. No reduction in z or f is needed. For several parameters abstract the last first. Equivalently apply the same induction to expressions with the other parameters already substituted.

**Lookup.** Give the input chooser A and each program state q a slot. For a list of handlers h₁ … hₙ let R = λs. s h₁ … hₙ. Write sᵢ = λx₁ … xₙ. xᵢ and

    Lᵢ = U (λv a b c. v sᵢ) K K K K.

A lookup reduces to R sᵢ and then to the chosen handler. Its syntax contains no R. Thus handlers can refer to lookups, including themselves, without circular definitions. A and Qq below denote lookups. Each library uses the same state handlers. Its A handler on w,r returns one of the following, the left in one library and the right in the other.

    F (A w (Z r))       |       Qstart r N w

Use N e f g = e, Z r e f g = f r, O r e f g = g r as compiled functions. On r,l,w the state handlers for swap, push bit b, pop and signal respectively return the following, with T0 = Z and T1 = O. Use V = K I as the empty counter.

    Qj l r w       Qj (Tb r) l w       r (Qe N) Qf Qg l w       w (Qj r l)

[Stack convention](../degree/details.md) · [Earlier instruction syntax](../weak/Row.lean)

---

## 3. Printing and the guard

The six alternatives at E w y are the four pushes, a join and a finish. Define the helpers by affine abstraction. Cell a y f returns f a y. Join a y returns y (Take a). Take a b y returns Cell (b a) y. Top a y returns a.

    E (P w) (Cell a y)     |     E (P w) (y Join)     |     F (A w N) (y Top)

Here a is any one of B, K, E and U. From X = E V I we can put any tree t on the stack by induction, leaving it untouched. For B E push B, push E, then join. Cell E (Cell B I) Join reduces to Cell (B E) I. Finish to get F (A (P³ V) N) (B E). Two increments and start give two nested F frames on the first child with input 2. Four signals suffice. In general m operations need m+1 signals, since P passes its tail to the continuation and V returns I. For a productive i we obtain F (Fⁱ I) t. For several holes take the application tree of copies of X and the same tree of copies of that pattern.

**Guard lemma.** Let g be any reduct of A (Pᵈ v) N for arbitrary v. Let L count leaves other than B, including variables. If L(g) ≤ k and each input i ≤ k has at most b signals, then d ≤ b+k.

Fix the finite path to g. Label each initial U and E separately. A contracted occurrence records its rule choice and the labels of the fresh U and E occurrences in its body. Argument occurrences keep their labels. No step copies an argument. Thus each label has at most one contraction and all records are finite trees, even inside v. For an uncontracted E give no rule. For an uncontracted U use the usual rule with R replaced by a fresh inert atom. Keep K unchanged. Tag the K in each initial token’s outer K J, and the K of F in each recorded increment body. Tags do not change rules.

The labelled path still reaches a decoration of g. These deterministic rules terminate. A recorded contraction replaces one record by its descendants, a strict decrease in total remaining tree size. A default U consumes its occurrence. K steps only discard and shorten. Disjoint steps commute. In nested steps the inner one lies in an argument and can be taken after the outer step if it survives. Thus normal forms are unique. After g no recorded contraction remains. No subsequent step introduces a tagged K or copies one.

[Original guard with separate state symbols](../weak/RowGuard.lean) · [Cost definitions for that system](../weak/RowCost.lean)

---

## 4. Why early steps cannot pay for printing

Normalize the same labelled source another way. Follow the displayed computation, delaying all work in unused branches and the counter tail. Administrative U steps ignore their library even at a default. At a lookup the selected handler is delivered exactly, or the inert atom is applied to the selector and all remaining arguments. This last form retains its arguments. The labelled substitution calculation works with arbitrary labels on the administrative U occurrences since each drops R via K.

Only finitely many recorded lookups can succeed. Before starting, each successful increment leaves one permanent tagged F around the next call. With i such frames, a stop at a default chooser keeps the whole counter. If the program starts, its stacks are the prescribed input. Canonical pops select exactly the specified branch. After h signals, as long as h < d, the counter has d−h original layers. If i > k the normal form already keeps more than k tags, impossible since all tags in that form must survive at g. Otherwise, if d > b, at most b layers can be removed before a default lookup. This also covers a default at a pop destination. In the final normalization F is permanent and P w is an underapplied U with normal fixed arguments. Thus at least d−b tags survive. This proves the lemma.

**Exclude every forged source.** Fix k and b as in the lemma. Put D = 1+b+k. Let M count B leaves. Assign B cost one and other leaves zero. Add costs at applications. Allow F cost zero. Also allow cost n at E w y or F w y when the two argument costs sum to at most n+d. For E require w = Pᵈ v. For F require w a reduct of A (Pᵈ v) N. Costs are natural numbers.

Any possible cost can only decrease along a path, meaning some new cost is at most the old one. Under a discount, internal steps preserve the P prefix or the guard. At an E step a push adds at most one, a join adds zero and either adds one layer. Finish transfers the discount to F. With no discount use depth zero. No proper function prefix of a K or U redex is discounted. Their rules never copy parameters and their fresh syntax costs zero, since every B in the library lies in a literal F. These cases prove the assertion by induction on the cost derivation, including reductions inside either child.

[Affine compilation and finite histories](../research/approaches/A034.md) · [Earlier cost argument](../degree/README.md)

---

## 5. The count and the degree

When L ≤ k, induction on possible costs gives M ≤ n + D L at cost n. This is immediate at leaves and additive applications. For F alone the single K pays for B. At a discounted application, the subterms meet the same bound on L. For E, the d tokens contribute at least d nonmarkers. For F, the guard lemma gives d ≤ b+k. Hence the extra B and the possible discount together cost at most D, paid by the one nonmarker in F or E.

Suppose no input is productive. For an alleged witness X,C take k to be the number of nonmarkers in the fixed parts of C. The finitely many inputs up to k have a common finite signal bound b. Use targets made of arbitrarily many B leaves and no other symbol. At C[t] we have L = k and at least as many B leaves as t. Yet X starts with cost M(X), so M(C[t]) ≤ M(X)+D k, a contradiction. This proof works for any positive hole count and open witnesses.

**Completeness.** For a Σ⁰₃ predicate ∃i ∀j ∃s R(e,i,j,s) with decidable R, on input i search in order for witnesses for j = 0,1,… . Signal once per success. For a Π⁰₂ predicate ignore i. Encode the fixed parameter e in the finite control. A tape is simulated by two stacks using fixed-width binary blocks as in the [finite compiler lemma](../degree/details.md). Replace a pad by successive pushes. Use no pad when the input is already on the stack. The resulting finite control, selectors, handlers and four rows are computable from e. For the pair test supply X and F I □, choosing zero increments. Failure in the Π⁰₂ reduction leaves no productive input.

Conversely, guess a finite source and pattern, then require for each closed target a checkable finite path. For a supplied pair omit the guess. These give the claimed upper bounds by the [arithmetical hierarchy](https://math.berkeley.edu/~marks/notes/computability_notes_v1.pdf#page=69).

**Scope.** This is an ordinary mathematical proof. The [earlier Lean proof](../weak/RowResult.lean) applies to the larger alphabet. This compression uses a different implementation and a separate finite-history argument. It gives no minimum alphabet size or hardness result for a switch restricted to pure SKI bodies.

[Earlier degree paper](../degree/README.md) · [Source notes](../sources/README.md) · [Original problem](https://tlca.di.unito.it/opltlca/problem10.pdf)
