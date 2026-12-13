# Why one weak combinator cannot generate every insertion

**Theorem.** Let X be a finite SKI term and C any fixed one-hole context. We prove the stronger version allowing variables in both. Put

    P₀ = S,     Pᵢ₊₁ = K Pᵢ,     mᵢ = K K Pᵢ.

There is a bound B such that X ↠ C[mᵢ] implies i < B. Hence no X and C work for every closed target, in either weak SK or weak SKI.

The first two markers are K K S and K K (K S). All mᵢ reduce to K in one step. Thus every C[mᵢ] is convertible to C[K]. We must reach the literal expression by forward steps. The key is to assign each term a finite set of indices that can only shrink under reduction. We build the test for C from the inside out. For all sufficiently large i, the set at C[mᵢ] contains i. At each layer we use the common exit C[K] to control what happens before erasure.

[Richard Statman](https://tlca.di.unito.it/opltlca/problem10.pdf) asked the question. [Xuyang Peng, Theorem 1.3 and Section 8](https://hexagonmath.org/pdf/2612.01327v1#page=18) proved the negative answer. We use his markers, head projections and test for a trailing argument. We replace finite replacement and the comparison of event counts by an order argument and a cutoff for each finite pool.

## 1. Small arguments and ranks

Terms are application trees over variables, S, K and I. Application associates left. A context is the hole, C A or A C, where A is any term and C a smaller context. Closed terms contain no variables. SK omits I and its rule. Write ↠ for any finite sequence, including none, of contractions anywhere in a tree.

    K a b → a,     S a b c → a c (b c),     I a → a.

Choose increasing finite pools D(b) exhausting the terms. For instance start with S, K, I. At stage b+1 add variable b and all applications of two terms from stage b. Call an argument small at b if some term in D(b) reduces to it. A move at b contracts disjoint redexes whose arguments are all small at b. Such a move is a reduction, since disjoint contractions can be performed in any order. Allow the empty move. Any finite reduction uses some finite budget b, since each of its arguments belongs to some pool.

A **rank** F assigns each term T a finite set F(T) of natural numbers. Require F(Y) ⊆ F(X) if X ↠ Y. Independently require that, for each b, some L protects all i ≥ L across every move at b. This means i ∈ F(X) implies i ∈ F(Y) for such a move. Increase L so no small argument at b carries i ≥ L. Indeed, all indices on small arguments pull back into the finite union of the sets F(T) over T ∈ D(b). This last bound alone does not give protection. We prove protection separately for the first rank and for every lift.

[Lean definitions](../weak/Budget.lean) · [Theorem statements](../weak/Lift.lean#L96-L116)

---

## 2. What survives a contraction

**Commutation.** A move at b from X to Y can be pushed along any path X ↠ V. There is a move at b from V to V′ with Y ↠ V′.

To see this, compare two sets of disjoint contractions from X. Process each outermost redex in their union. Disjoint regions commute. If both sides select the same redex, both results coincide there and no further move is needed in that region. Otherwise all selections of the other side inside it lie in arguments, since every shorter rule prefix is unsaturated. Contracting inside first preserves smallness. Contracting outside first leaves the inner selections in surviving argument copies. K drops its second argument, S copies the third twice and I passes its argument unchanged. These selections are disjoint and keep their budget. This gives a square preserving each side's budget. Iterate along the path. Tiling two paths with these squares also gives confluence.

Our first rank F₀(T) contains exactly the i with T ↠ Pᵢ. The Pᵢ are distinct normal forms. Two reachable normal forms must agree by confluence. If T ↠ Y and T ↠ Pᵢ, their common reduct must be Pᵢ. Thus F₀ is finite and invariant. It satisfies protection for every budget.

**Observation.** Fix F and k ≥ 0. Read a term as an atom followed by its arguments. A head step contracts the shortest saturated prefix, consuming the first two arguments of K, three of S or one of I. With n arguments and arity r ≤ n, the remaining count is n−r in the input list, regardless of the output. If no step is possible, repeat that state forever. At each time record the largest i+1 among the hits defined below, or zero if there are none.

An argument A carries i if i ∈ F(A). A **hit** at i means that the step leaves at most k arguments and consumes some argument carrying i. A **pending** i means that the argument with exactly k others to its right carries i. A **focus** is either. In S K mᵢ I with k = 1 the marker is pending for any rank carrying i on mᵢ. The first step consumes it and yields K I (mᵢ I). The next step erases the entire argument mᵢ I.

**Projection.** For a move X to Y, mark the disjoint redexes in X. To match a head state of Y, take marked head steps on the X side alone until none remains. Each removes one mark and contains no others. Any remaining mark lies inside an argument, since the only possible redex on the spine is the head redex. The heads and list lengths now agree, with corresponding arguments related by moves. Step together. On K keep the first argument's marks only. On I pass them through. On S copy the third argument's marks twice and keep the others. Contracting all transported marks therefore produces exactly the next Y state. Newly formed redexes receive no marks. Stopped states match forever. This matches all Y times in increasing order to X times.

Hits pull back at matched times by rank pullback on each argument. Hits at i ≥ L survive forward by protection. Skipped labels are ≤ L by smallness. Thus the same map sends labels back to at least their value and matches the labels above L exactly, in order and onto. Composing bijections on the positions above L keeps L unchanged for any number of moves at b. Every finite path has some budget, hence some threshold.

[Moves and focus](../weak/Events.lean) · [Head alignment](../weak/Project.lean)

---

## 3. The first positive label on a detour

Fix a rank F, a position k, a term X and a budget b. Consider all diagrams

    X ↠ V ↠ R     and     U ↠ R by moves at b,     U ∈ D(b).

There is no uniform budget on either arrow through V. Write W(T) for the word of labels in Section 2.

**Order lemma.** The first positive label of W(V), when present, is bounded uniformly over these diagrams.

Fix U. If there are no diagrams use bound zero. Otherwise choose one ending at R₀. Take H to be the larger of this path's threshold for X ↠ R₀ and the uniform one for b. Delete labels ≤ H. The words of X and U both equal the filtered word of R₀, by projection. Every allowed R also has U's filtered word, since U ↠ R uses budget b. Call this common subsequence A.

If W(X) is bounded, projection suffices. Otherwise A has unbounded labels. Identify the positions of A in X and R by their order. Project **along the actual path** from R back through V to X. High labels can only grow going back. Thus we have a strictly increasing injection of the positions of A into themselves.

This very injection is an order bijection on the subsequence above a possibly larger cutoff, by projection on the actual path. The j-th such position must map to the j-th, even for repeated labels. Those fixed positions occur arbitrarily late, since the labels are unbounded. An increasing injection fixing arbitrarily late positions fixes all positions. Indeed it maps each prefix ending at a fixed point bijectively onto itself.

Fix a position n in W(X) whose value exceeds H. Its partner in R projects through a positive position in V back to n. Hence the first positive position in V projects to a position at most n. Its value is bounded by the maximum of the fixed prefix through n in X. Take the maximum of these bounds over U ∈ D(b).

**Visit bound.** Write J(b,X) for the indices i for which some such V has an initial focus at i. We claim that J(b,X) is finite.

Suppose it is infinite. Each focus pulls back to a focus somewhere in the head run of X. For one move, use the matched state in Section 2. Each target argument corresponds to the source argument at that same position. Pull back its test. Both copies after S have their own positions. Erased arguments need no match. Iterate for a path. This works even for a slot that is never consumed.

Until a pending argument is consumed, each head step leaves more than k arguments untouched. The argument remains literally the same, with k to its right. Its consumption gives a hit. Therefore all indices seen as foci in X but never hit there belong to the rank of one argument. Compare two such observations at the later time on the same deterministic run. The earlier argument is still in the unique slot with k to its right. S can duplicate it only by consuming it, which would already give a hit. That argument carries finitely many indices.

[Order lemma](../trace/Rigidity.lean) · [Pulling back a focus](../weak/Detour.lean)

---

## 4. From visits to the outer context

Thus if J(b,X) were infinite, W(X) would have unbounded labels. Every W(V) has a positive label by the high bijection for its own path. If V starts with a focus at i, its first positive value exceeds i. An immediate hit suffices. Otherwise the argument must still be pending at the first positive step. This step leaves at most k arguments, so it consumes the argument. This contradicts the order lemma for unbounded i and proves the visit bound.

**Lift.** Choose t(b) strictly above every index in J(b,T) for every T in D(b). Define

    G(X) = { i | for some b,  i ≥ t(b)  and  i ∈ J(b,X) }.

Choose n with X ∈ D(n). For every b ≥ n, X ∈ D(b), so all its visit indices are below t(b). Only b < n can contribute, each with a finite set. Prepending a reduction gives pullback.

Suppose a move at c sends X to Y. Take i ∈ G(X) at least both t(c) and the threshold L of Section 1 for F at c. Choose a witnessing budget b and diagram. Push the move along X ↠ V ↠ R to obtain Y ↠ V′ ↠ R′, with vertical moves at c. The initial focus survives at V′. A skipped head step cannot hit i by smallness, so a pending i persists across skips. At alignment, protection transfers the focus to the corresponding argument. The path from U to R′ now uses budget d = max(b,c). If b ≥ c then t(d) = t(b) ≤ i by the witness. Otherwise t(d) = t(c) ≤ i by hypothesis. Thus i ∈ G(Y).

This proves protection for G with threshold max(t(c), L), independent of X and b. The only protection used was that of F. Starting at F₀, induction on the number of lifts now gives all three rank properties at every stage.

**Follow the hole.** By induction on C, choose a rank F and k giving an initial focus at i on C[mᵢ] for every sufficiently large i. At the hole use F₀ and k = 0. The K step consumes Pᵢ. For C A use the same F and k+1. A hit now leaves at most k+1 arguments. A pending argument now has exactly k+1 to its right. For A C use the lifted rank G and position 0. Use X = V = C[mᵢ] and R = U = C[K] at one fixed b with U ∈ D(b). The outside paths are empty and V → R erases the payload. For i ≥ t(b) this visit qualifies. Thus G(C[mᵢ]) contains i eventually. It gives a pending i at k = 0 in the new application.

For the final pair F,k, lift once more using U = C[K]. This turns the initial focus into membership in the new rank at C[mᵢ]. Now every reachable C[mᵢ] with i sufficiently large forces i into a fixed finite set at X. This proves the theorem. All SK steps are SKI steps and every marker is closed SK. This also excludes Statman's nontrivial contexts. The proof covers these two signatures only.

**Corollary on paper.** For a fixed positive number of identical holes, reduce all markers except one to K. This gives a fixed one-hole context, so the same conclusion follows.

[manyHits](../weak/Detour.lean#L76-L91) · [liftedStable](../weak/Lift.lean#L34-L52) · [observe](../weak/Lift.lean#L76-L88) · [contextRank and conclusion](../weak/Lift.lean#L89-L116)
