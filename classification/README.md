# Which systems generate every tree?

Take two symbols with rules A → B and B → A A. From A we can reach A or B, or split into two copies of A and continue independently. For instance A → B → A A → B A → B B. To produce T A in the fixed context □ A, split once and grow just the left child. Changing the second rule to B → A B destroys this ability. The right child can never get back to A.

**Theorem.** Give each of n > 0 symbols exactly one rule f x₁ … xₘ → r. The arity m can be zero. The parameters are distinct. The finite tree r uses application, any symbols and any of these parameters, with omission and repetition allowed. Rules contract at any position by substitution, without matching inside arguments. Application associates left. Write ↠ for zero or more forward steps.

There is a term X and a fixed finite pattern C with one or more holes such that X ↠ C[T] for every closed T **if and only if** the symbols can be ordered as follows, with these exact rules.

    A₁ → A₂ → … → Aₙ → A₁ A₁

In particular all arities are zero. This also characterizes Statman's nontrivial one-hole version. Necessity even permits the bare hole, and the chain gives the fixed context □ A₁. A closed term is any application tree over the symbols. X and the fixed parts of C may also use variables. All holes receive the same T. Separately, if n = 0 there are no closed targets. Use a variable v as source and □ v as context.

Peng answered Statman's TLCA 10 negatively for weak SK and SKI and positively for lambda β and βη. We extend the weak case to these finite deterministic systems. The key is to give the translated generator extra reduction steps. Even if its own rules never erase, the extra steps let us test a family of targets that can all erase to one term.

## 1. The case of constants

When all arities are zero, an application never loses its root. Before the first application, rewriting an atom is deterministic. Thus if X reaches an application, the first split is unique, including when X already has that shape. All subsequent steps occur in one child or the other. Keep just those on the side of a chosen hole. Its starting child is independent of the target. Repeating along one fixed hole gives a single term reaching every closed tree.

This term must be a symbol A to reach even one symbol. Its path to the first split must visit every symbol and cannot repeat one, since repetition would prevent a split. To reach A A, both children must reach A. Only A itself can do that, since every other symbol occurs strictly later on the path. This proves necessity. Conversely stop on the desired symbol for a leaf. For an application, split into A A and generate the children by induction. Try each start for at most n steps, checking coverage and the final split. No bound on targets is involved.

[Rules](../weak/Compiler.lean#L6-L42) · [Pattern](../weak/Signatures.lean#L91-L107) · [Ground proof and test](../weak/Ground.lean) · [Classification](../weak/Classification.lean#L14-L68)

---

## 2. Why some head must run forever

In weak SKI use K a b → a, S a b c → a c (b c), I a → a. A head step contracts the saturated prefix on the left spine, following function children. Iterating gives the head run. Call a term **idle** if no head step is possible. Call it **dark** if no reduct is idle.

**Simulation.** Bracket abstraction of a variable x gives I for x, K a for a different atom a, and S applied to the two abstractions for an application. On supplying an argument, the abstraction reduces to substitution, by induction. Iterate for any finite vector. To compile recursion, introduce slots z₁,…,zₙ. In body j replace every symbol k by zₖ z₁ … zₙ. Abstract the parameters, then the slots, to obtain code Dⱼ. Interpret symbol j as Dⱼ D₁ … Dₙ. Preserve variables and application. Feeding the slots their codes restores exactly the symbol images. Feeding the actual arguments now simulates a rule. Every forward path therefore translates forward.

After slot substitution any positive-arity symbol reaches idle, since the outermost abstraction is I, K with one argument or S with two. For arity at least two Lean wraps the parameter abstraction f before abstracting the slots. Put H(f,t) = S (S (K K) f) t, so H(f,t) a ↠ K (f a) (t a) → f a. Let g be an abstraction sending a to H(f a,K a). Use H(g,S). This is idle and H(g,S) a b ↠ H(f a,K a) b ↠ f a b.

**Projection.** For any X ↠ Y a state on X's deterministic head run has Y's head atom and argument count, with each argument reducing to its counterpart. For one step, take it first if on the spine. Otherwise mark the contraction inside its argument. To match any further head steps, do the same head steps on the source side. Carry the inside change through surviving arguments, losing it at erasure or copying it under S. After each step, first perform any transported change now on the spine. These changes are disjoint, so each such skip removes a mark without copying another. No new redex receives a mark. Iterating backwards over the original path gives the assertion.

**Finite projection.** Suppose the translation of every closed original tree has an idle reduct. Close all original paths by replacing variables by one symbol. This preserves rule instances and closed targets T. Translate afterwards. No idle state is being substituted into.

Follow one hole. At each level keep a finite set of SKI sources collectively reaching every required translated instance, initially just the translated generator. Discard sources reaching no instance. Each remaining source reaches idle because one such instance translates a closed tree. Project this path to idle. Equal head and argument count give a finite head run.

At an application take the chosen child of every application state on these runs. Projection preserves coverage, since both children reduce to the required ones. Repeat. Even for K T, head termination at the next level comes from the hypothesis on T itself. At the hole the finite runs bound all argument counts. Yet the left comb of i+1 copies of a symbol translates with at least i arguments. Thus universality requires a dark closed translation.

[Simulation and wrapper](../weak/Compiler.lean#L117-L228) · [Closing](../weak/Closing.lean) · [Finite projections](../weak/HeadBound.lean)

---

## 3. Giving different targets a common exit

It remains to exclude the coexistence of a dark closed translation U and a non-dark one h under universality. We need targets that carry different information yet can all discard it. The rules may never erase anything. We will allow an extra deletion **only in the proof**. An impossibility for this larger relation suffices.

Ordinary SKI is confluent. Indeed disjoint parallel contractions commute across one another by retaining, copying or dropping inner contractions in the arguments of an outer one. Equal root choices agree. Tiling paths gives a common reduct. An idle term stays idle, since only its arguments can change. Darkness persists under reduction by definition. Conversely a dark reduct and an idle reduct would have a common descendant both dark and idle. For dark x the root of x a persists. An ordinary root redex would require some reduct of x to be an idle partial head. Thus x a stays an application with separately reducing children, and is dark too.

In particular a divergent function can keep any argument visible. We use two dark arguments as a guard on the function before allowing it to discard a third.

Let Q₀ mean dark. Say Qᵣ₊₁ holds of t when some ordinary reduct is x a with Qᵣ(x) and dark a. Each such property implies darkness by induction using persistence of the split and backward invariance of darkness. Dropping one test level on the left inductively gives all lower tests. All are invariant under ordinary reduction. For forward invariance join the witness to the new reduct. Its split persists and induction preserves the tests on both children. Reverse invariance follows by prepending the step.

    Add x a → x exactly when Q₂(x) and dark a.

Close this rule and the ordinary rules under both application children. The guard is defined entirely by ordinary reduction. There is no circular reference to the new relation.

**Stability.** Define comparison inductively. A term compares to itself, any two Q₂ terms compare, and two applications compare when their respective children compare. An ordinary contraction on either side can be matched on the other. Inside such a block take zero steps. Outside, any intersected block lies in an argument, since a proper function prefix of a redex is idle. Contract on both sides. I keeps the compared argument, K keeps only the first, and S uses the third comparison twice in the two new applications. Idle status agrees too. A head redex inside a block might differ, but a dark block on the spine means that both sides have a head step. Hence darkness agrees by matching paths to idle.

By symmetry the comparisons preserve darkness in both directions. They also preserve Q₁ and Q₂. Match the path to a witnessing split. If the whole resulting term is a compared block, both sides already satisfy the test. Otherwise compare the two children inductively, using darkness on the right and the previous test on the left. A deletion compares a Q₂ block with another Q₂ block, since its source even satisfies Q₃. Thus all three tests survive deletions anywhere. In particular the deletion condition at an application stays true or stays false under reductions of its children.

[Ordinary invariants and comparison](../weak/Opaque.lean) · [Deletion stability and diamonds](../weak/Prune.lean)

---

## 4. What a head computation can observe

Now ↠ includes deletion. Let D(b) consist of terms with at most b nodes and variable indices below b. Only finiteness, inclusion as b increases, and exhaustion are needed. Call t small at b if d ↠ t for some d in D(b). A move at b contracts any disjoint set of redexes, possibly empty, requiring small arguments. For deletion charge only the discarded argument. Every finite path uses some budget.

Two moves from the same term complete to a square preserving each budget. For an ordinary redex all proper function prefixes are idle, so no inner deletion is possible there. Changes inside arguments work as before. At a deletion x a → x, inner changes x ↠ y and a ↠ c preserve eligibility by Section 3. Delete after those changes or keep just the changes to x after deleting. Smallness persists. At the same position the two rules cannot compete. An ordinary redex has an idle function, while a deletion needs a dark one. This proves the square recursively on disjoint regions, hence confluence. In particular if X moves to Y at b and X ↠ V then V moves to some V′ at b with Y ↠ V′, by one square per step.

For example take Q₂(p), dark U and x = K p U. Then Q₂(x). Both the outer deletion and the inner K step are possible. From x U either delete to x and contract to p, or contract inside to p U and delete to p.

A **rank** F assigns each term T a finite set F(T) of natural numbers. Say T carries each index in F(T). Two conditions define a rank. If X ↠ Y then F(Y) ⊆ F(X). For each b there is an L = L(b) such that for every move X to Y at b, every i ≥ L in F(X) also belongs to F(Y). Enlarge L past the indices of all pool members. Then no small argument carries i ≥ L.

**Observation.** At each time perform the outermost eligible deletion on the left spine, if any. Otherwise perform the ordinary head step, repeating a stopped state forever. If a deletion is selected, read the spine from the root and stop at that site. Only arguments at or outside the selected deletion are visible. Without a deletion all are visible. Fix F and k ≥ 0. A hit at i means the selected contraction has at most k arguments outside it and consumes an argument carrying i. An ordinary head step consumes its rule arguments. A deletion consumes only its discarded argument. At each time record max({0} ∪ {i+1 | i is hit}). The resulting infinite sequence is W(X). A stopped state contributes zero.

An index i is pending if the visible argument with exactly k arguments outside it carries that index. A **focus** is a hit or a pending index. For example with k = 1 in (x a) c, the candidate slot is a. If the outer application permits deletion, a is hidden. If only x a permits it, an index carried by a is both pending and hit. A pending argument either gives a hit or survives unchanged in its slot. Indeed any selected step leaving at most k outside arguments consumes that slot, by visibility. A step deeper inside preserves visibility by Section 3. This also proves that a pending index gives a hit at the first positive label, if present.

The proof adapts Peng's head projection and trailing argument test to a relation in which a deletion can hide a whole prefix. We use a bound on the order of large observations in place of a count of late events.

[Moves and ranks](../weak/Prune.lean) · [Head steps and slots](../weak/Observation.lean) · [Words](../weak/Visits.lean)

---

## 5. The first positive observation is bounded

**Alignment.** For a move X to Y at b, map times of Y strictly increasingly to times of X. To align the current move, skip selected head steps of X belonging to it. More precisely, descend the function path. At a contracted root take that step, leaving the identity comparison. At a deletion site not contracted by this move, stop descending and relate both children by moves. Else descend past the outside argument, which is related by a move. Eligibility agrees at every retained application by Section 3. The aligned states have the same visible spine. Each pair of visible arguments is related by a move at b. At the inner end either the atoms agree or both states stop descending at a deletion, with retained functions related by a move at b. Step together. A deletion retains the move on its function, ordinary steps transport moves as in Section 2, and stopped states agree on stopping. This restores a move at b between successors, so the construction repeats.

At matched times write x and y for the labels on X and Y. Each hit on Y pulls back on the corresponding argument, so y ≤ x. If x > L, a maximizing hit on X carries x−1 ≥ L. Protection transfers it to the same visible argument on Y. Thus y ≥ x too. Every unmatched time on X is skipped, so its consumed arguments are small and its label is at most L. Hence the map bijects positions above L in order and preserves their labels. These matches compose at b.

A focus pulls back at matched times, even in a pending slot. Conversely an initial focus at i ≥ L survives a move as an initial focus. No skip can hit i, so pending indices survive skips. Protection then applies at alignment.

**Visit.** Keep F and k fixed throughout. Fix X and b. Consider diagrams X ↠ V ↠ R and U ↠ R, with U in D(b) and only the last path restricted to moves at b. Write J(b,X) for all indices focused initially at some such V.

We show that the first positive label in W(V), if present, is bounded independently of the diagram.

Fix U admitting a diagram. Choose one endpoint R₀. Pick H at least the threshold for b and one for X ↠ R₀. Delete labels at most H. The remaining words of X and U both equal that of R₀ by alignment. Every possible R shares U's remaining word because the path from U uses budget b. If W(X) is bounded, all labels at V are bounded by pullback. Otherwise the common word is unbounded.

Number the retained positions from zero. Project them from any R back through V to X. Labels cannot decrease going back, so this gives a strictly increasing map from these indices to themselves. Above a higher threshold covering both actual paths through V it restricts to an increasing bijection of the corresponding subset onto itself. It fixes that subset pointwise. The subset is unbounded. For any fixed index, strict increase forces every earlier index to be fixed. In particular the first retained position projects to the first retained position. The matching position in V is positive by pullback. Its first positive time therefore projects no later than that fixed position of X. Its label is bounded by the maximum in this fixed prefix of X. Take the maximum over the finite pool.

[Alignment](../weak/Align.lean) · [Order lemma](../trace/Rigidity.lean) · [Visit argument](../weak/Visits.lean)

---

## 6. Raising the test through one argument

**Visit bound.** J(b,X) is finite. Suppose otherwise. Pull the initial foci in the diagrams back to times in X's single deterministic run. Infinitely many distinct indices are now focused somewhere on that run.

Consider the indices that are focused but never hit. If there are any, pick the earliest time when one is focused. Its slot with k arguments outside it must remain visible and literally unchanged forever, by Section 4. Copying or dropping it would already give a hit. At any later observation of another never-hit index, that same argument occupies the unique slot. All such indices belong to the finite rank of this one term.

Thus infinitely many distinct indices are hit on X's run and W(X) is unbounded. Now fix any diagram witnessing i in J(b,X). Take the threshold H for this particular path X ↠ V. Since W(X) is unbounded, choose any time j with W(X)(j) > H. Its matching label on V is positive. The index responsible for this high value need have no relation to i. Even H much larger than i causes no problem.

Take the first positive time on V. If i was initially hit, this time is zero. Otherwise the argument carrying i was pending and survives until this first hit, which must consume its slot. Either way the first positive label is at least i+1. Section 5 bounds that label independently of the diagram. This contradicts the assumed infinitude of J(b,X).

**Lift lemma.** Fix a rank F and a slot k. For each b choose t(b) strictly above all indices in J(b,T) for T in D(b), using zero for an empty union. Define

    G(X) = { i | some b satisfies i ≥ t(b) and i belongs to J(b,X) }.

Once X belongs to D(b) that budget contributes nothing. Only finitely many earlier budgets remain, each with finitely many visit indices. Prepending a path gives pullback.

To prove protection, suppose X moves to Y at c. Fix i in G(X) with i ≥ max(t(c),L(c)). Let b and X ↠ V ↠ R, U ↠ R witness membership. Push the move along both parts to obtain Y ↠ V′ ↠ R′ with moves at c from V and R to V′ and R′. Section 5 transfers the initial focus at i to V′. Extend the pool path to R′. The same U lies in D(d) for d = max(b,c) and the extended path uses budget d.

If b ≥ c the witness gives i ≥ t(d). If b < c the new threshold gives it. No monotonicity of t is used. There is no protection requirement below this threshold. Thus G is a rank.

**Useful consequence.** If T has an initial focus at i for this F,k and T ↠ E for one fixed E, choose b once with E in D(b). For every i ≥ t(b) the diagram starts at T, visits T and ends at E. The path from the pool member E is empty. Thus G(T) contains i. This works for arbitrarily many different T with this exit, even when no single pool contains all those T.

[Visit bound](../weak/Visits.lean#L300-L369) · [Cutoff and lifted rank](../weak/Visits.lean#L370-L421)

---

## 7. The test at a fixed hole

**Markers.** With U dark and h non-dark as in Section 3 put

    P₀ = U h U,     Pᵢ₊₁ = Pᵢ h,     Z = U U U,     Mᵢ = Z Pᵢ.

All codes Pᵢ are dark. Each Mᵢ deletes to Z since Q₂(Z). No two codes have a common reduct, even allowing deletions. A dark function cannot enable an ordinary root step. An appended h cannot be deleted since it is non-dark. In P₀, the prefix U h fails Q₁ because its final h persists under ordinary reduction. Hence it fails Q₂ and cannot discard the last U. Section 3 keeps each guard false under changes to the children. Thus a common reduct of successor codes splits into a common reduct of their prefixes and one of the two last arguments. Peel until a dark U would have to join a non-dark h, impossible. Let F(T) consist of the i such that T and Pᵢ have a common reduct. Confluence joins any two witnesses, so at most one i is possible. Every path from T preserves membership by confluence and reflects it by prepending that path. Thus F is a rank.

**Visibility lemma.** For each fixed one-hole C choose a rank F, a slot k, an exit E and a threshold N so that for every i ≥ N there is a Yᵢ with

    C[Mᵢ] ↠ Yᵢ ↠ E     and an initial focus at i on Yᵢ for F,k.

At the hole take the code rank, slot zero, Yᵢ = Mᵢ and E = Z. The deletion is a hit. Inductively append a fixed term a. If E a permits deletion then so does Yᵢ a. Take the added step Yᵢ a → Yᵢ and keep the old data. Otherwise retain a on both Yᵢ and E and increase k by one. The outer application hides nothing. A pending argument now has one more outside argument and an old hit leaves at most k+1.

For left application by a, lift the old test. Fix b with E in D(b). Use start and intermediate term Yᵢ, endpoint and pool source E. For i ≥ max(N,t(b)), this gives i in G(Yᵢ). It is pending at zero in a Yᵢ with exit a E. For example K Mᵢ is idle. The lifted test sees Mᵢ in its last slot without taking a head step. Here E was Z, independent of i. The new exit is K Z.

One final lift with the fixed exit puts all sufficiently large i into a rank at Yᵢ. Every source reaching C[Mᵢ] must carry i by pullback, even across the added deletions. Its rank is finite. Each marker is the translation of the same application tree built from the two closed preimages. Delete other copies to Z to handle repeated holes. Section 2 gives U, and any positive arity supplies h. This contradiction completes the proof.

**Scope.** A missing rule can be replaced by c → c without changing paths. A system with that loop cannot have the required chain. Competing rules change the result. With D → D D, D → I and I x → x, the symbol D reaches every tree over D and I by induction, despite the unary rule. These observations are ordinary corollaries outside the formal grammar.

[Visibility and bound](../weak/Shield.lean#L117-L156) · [Transfer](../weak/Nonerasing.lean) · [Statman](https://tlca.di.unito.it/opltlca/problem10.pdf) · [Peng, §8](https://hexagonmath.org/pdf/2612.01327v1#page=18)
