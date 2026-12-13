# Which systems generate every tree?

Take two symbols with rules A → B and B → A A. From A we can reach A or B, or split into two copies of A and continue independently. For instance A → B → A A → B A → B B. So A can also produce every T in the fixed context □ A. Changing the second rule to B → A B destroys this ability. The right child can never get back to A.

**Theorem.** Give each of n > 0 symbols exactly one rule f x₁ … xₘ → r. The arity m can be zero. The parameters are distinct. The finite tree r uses application, any symbols and any of these parameters, with omission and repetition allowed. Rules contract at any position by substitution, without matching inside arguments. Application associates left. Write ↠ for zero or more forward steps.

There is a term X and a fixed finite pattern C with one or more holes such that X ↠ C[T] for every closed T **if and only if** the symbols can be ordered as follows, with these exact rules.

    A₁ → A₂ → … → Aₙ → A₁ A₁

In particular all arities are zero. The answer is the same for exactly one hole under an application. A closed term is any application tree over the symbols. X and the fixed parts of C may also use variables. All holes receive the same T. With no symbols, no closed target exists and open witnesses work vacuously.

Xuyang Peng answered Statman's TLCA 10 for weak SK and SKI, and for the two lambda reductions. We extend the weak case to these finite deterministic systems. The key is to give a candidate generator extra reduction steps. Even if its own rules never erase, the extra steps let us test a family of targets that can all erase to one term.

## 1. The case of constants

When all arities are zero, an application never loses its root. Before the first application, rewriting an atom is deterministic. Thus if X reaches an application, the first split is unique, including when X already has that shape. Project every path to the same child at this split. Repeating along one fixed hole gives a single term reaching every closed tree.

It must start as a symbol A to reach even one symbol. Its path to the first split must visit every symbol and cannot repeat one, since repetition would prevent a split. To reach A A, both children must reach A. Only A itself can do that, since every other symbol occurs strictly later on the path. This proves necessity. Conversely stop on the desired symbol for a leaf. For an application, split into A A and generate the children by induction. Try each start for at most n steps, checking coverage and the final split. No bound on targets is involved.

[Rules](../weak/Compiler.lean#L6-L42) · [Pattern](../weak/Signatures.lean#L91-L107) · [Ground proof and test](../weak/Ground.lean) · [Classification](../weak/Classification.lean#L14-L68)

---

## 2. Why some head must run forever

We use ordinary weak SKI as an intermediate language. The three rules are K a b → a, S a b c → a c (b c), I a → a. A head step contracts the saturated prefix on the left spine, the path following function children. Call a term **idle** if no head step is possible. Call it **dark** if no reduct is idle.

**Simulation.** Bracket abstraction of a variable x gives I for x, K a for a different atom a, and S applied to the two abstractions for an application. On supplying an argument, the abstraction reduces to substitution, by induction. Iterate for any finite vector. To compile recursion, introduce slots z₁,…,zₙ. In body j replace every symbol k by zₖ z₁ … zₙ. Abstract the parameters, then the slots, to obtain code Dⱼ. Interpret symbol j as Dⱼ D₁ … Dₙ. Preserve variables and application. Feeding the slots their codes restores exactly the symbol images. Feeding the actual arguments now simulates a rule. Every forward path therefore translates forward.

Translation only has to preserve reduction. We never infer an original path from an SKI one. A positive-arity symbol alone reaches an idle term after slot substitution, by the outermost abstraction. Lean retains the earlier compiler's optional wrapper for arities at least two. It is an idle S with two arguments and releases the body applied to its first two inputs on receiving them.

**Projection.** For any X ↠ Y a state on X's deterministic head run has Y's head atom and argument count, with each argument reducing to its counterpart. For one step, take it first if on the spine. Otherwise it lies inside an argument. To match any further head steps, do the same head steps on the source side. Carry the inside change through surviving arguments, losing it at erasure or copying it under S. After each step, first perform any transported change now on the spine. These changes are disjoint, so each such skip removes a mark without copying another. No new redex receives a mark. Iterating backwards over the original path gives the assertion.

Suppose every closed translation can reach idle. Close any free variables by one symbol, which preserves the paths by substitution and leaves closed targets unchanged. At each prefix of the path to a chosen hole, any source reaching a filled subpattern now has a finite head run by projection to idle. Projection gives finitely many possible child sources. Keep only those reaching an instance of the next subpattern. Each such instance translates a closed tree. This avoids assuming that arbitrary subterms of a terminating term terminate. At the hole the remaining runs bound the argument counts. But the left comb of i+1 copies of a symbol translates with at least i arguments. Hence universality requires a dark closed translation.

[Simulation and wrapper](../weak/Compiler.lean#L117-L228) · [Closing](../weak/Closing.lean) · [Finite projections](../weak/HeadBound.lean)

---

## 3. Giving different targets a common exit

It remains to exclude the coexistence of a dark closed translation U and a non-dark one h under universality. We need targets that carry different information yet can all discard it. The rules may never erase anything. We will allow an extra deletion **only in the proof**. An impossibility for this larger relation suffices.

Ordinary SKI is confluent. Indeed disjoint parallel contractions commute across one another by retaining, copying or dropping inner contractions in the arguments of an outer one. Equal root choices agree. Tiling paths gives a common reduct. Idle terms stay idle under reduction, so darkness is invariant in both directions. For dark x the root of x a persists. An ordinary root redex would require some reduct of x to be an idle partial head. Thus x a stays an application with separately reducing children, and is dark too.

In particular a divergent function can keep any argument visible. We use two dark arguments as a guard on the function before allowing it to discard a third.

Let Q₀ mean dark. Say Qᵣ₊₁ holds of t when some ordinary reduct is x a with Qᵣ(x) and dark a. Each such property implies darkness, implies all lower ones and is invariant under ordinary reduction. For forward invariance join the witness to the new reduct. Its split persists and induction preserves the tests on both children. Reverse invariance follows by prepending the step.

    Allow deletion x a → x exactly when Q₂(x) and dark a.

**Stability.** Compare trees agreeing except at disjoint places where both subtrees satisfy Q₂. An ordinary contraction on either side can be matched on the other. Inside such a block take zero steps. Outside, any intersected block lies in an argument, since a proper function prefix of a redex is idle. Contract on both sides and transport the comparisons. Idle status agrees too. A head redex inside a block might differ, but a dark block on the spine makes both terms active. Hence darkness agrees by matching paths to idle.

The comparisons also preserve Q₁ and Q₂. Match the path to a witnessing split. If the whole resulting term is a compared block, both sides already satisfy the test. Otherwise compare the two children inductively, using darkness on the right and the previous test on the left. A deletion compares a Q₂ block with another Q₂ block, since its source even satisfies Q₃. Thus all three tests survive deletions anywhere. In particular the deletion condition at an application stays true or stays false under reductions of its children.

[Ordinary invariants and comparison](../weak/Opaque.lean) · [Deletion stability and diamonds](../weak/Prune.lean)

---

## 4. What a head computation can observe

Now ↠ includes deletion. Use increasing finite pools D(b) exhausting all SKI terms with variables. An argument is small at b if reachable from a pool member. For example enumerate the finite trees by size with variable indices bounded by b, increasing both bounds with b. A move at b contracts any disjoint set of redexes, possibly empty, requiring small arguments. For deletion charge only the discarded argument. Every finite path uses some budget.

Two moves from the same term complete to a square preserving each budget. Ordinary overlaps work as before. At a deletion x a → x, inner changes x ↠ y and a ↠ c preserve eligibility by Section 3. Delete after those changes or keep just the changes to x after deleting. Smallness persists. An ordinary rule and a deletion cannot share a root. This proves the square recursively on disjoint regions, hence confluence. It also pushes a move along any path.

A **rank** F assigns each term a finite set of indices. Reduction can only remove indices. For each b, moves at b must preserve membership of every i ≥ L for some L. Enlarge L past the indices of all pool members. Then no small argument carries i ≥ L.

**Observation.** At each time perform the outermost eligible deletion on the left spine, if any. Otherwise perform the ordinary head step, repeating a stopped state forever. If a deletion is selected, read the spine from the root and stop at that site. Only arguments at or outside the selected deletion are visible. Without a deletion all are visible. Fix F and k ≥ 0. A hit at i means the selected contraction has at most k arguments outside it and consumes an argument carrying i. Deletion consumes only its discarded argument. Record the greatest i+1 hit, or zero. The resulting infinite sequence is W(X). A stopped state contributes zero.

An index is pending if the visible argument with exactly k arguments outside it carries that index. A **focus** is a hit or a pending index. For example with k = 1 in (x a) c, the slot is a. If the outer application permits deletion, a is hidden. If only x a permits it, an index carried by a is both pending and hit. A pending argument either gives a hit or survives unchanged in its slot. Indeed any selected step leaving at most k outside arguments consumes that slot, by visibility. A step deeper inside preserves visibility by Section 3. This also proves that a pending index gives a hit at the first positive label, if present.

The proof adapts Peng's head projection and trailing argument test to a relation in which a deletion can hide a whole prefix. We use a bound on the order of large observations in place of a count of late events.

[Moves and ranks](../weak/Prune.lean) · [Head steps and slots](../weak/Observation.lean) · [Words](../weak/Visits.lean)

---

## 5. The first positive observation is bounded

**Alignment.** For a move X to Y at b, match each time of Y to an increasing time of X. To align the current move, skip selected head steps of X belonging to it. More precisely, descend the function path. At a moved root redex take that step. At an unchanged deletion site stop descending and relate both children by moves. Else descend past the outside argument, which is related by a move. Eligibility agrees at every retained application by Section 3. Thus visible arguments match by moves. Step together. A deletion retains the move on its function, ordinary steps transport moves as in Section 2, and stopped states agree on stopping. Repeat.

Labels cannot decrease on pulling back by this match. Above L the match is an order bijection preserving values. Indeed protection preserves a maximal high hit, and skipped steps have only small consumed arguments. Both statements compose along paths at b. A focus also pulls back to some time. Conversely an initial focus at i ≥ L survives a move as an initial focus. No skip can hit i, so pending indices survive skips, then protection applies at alignment.

**Visit.** Fix X and b. Consider diagrams X ↠ V ↠ R and U ↠ R, with U in D(b) and only the last path restricted to moves at b. Write J(b,X) for all indices focused initially at some such V.

We show that the first positive label in W(V), if present, is bounded independently of the diagram.

Fix U admitting a diagram. Delete labels at most H, where H covers the threshold for b and for one chosen path from X through V to R. By alignment the remaining words of X, U and every possible R coincide. If W(X) is bounded, all labels at V are bounded by pullback. Otherwise the common word is unbounded.

Project the retained positions of any R back through V to X. This gives a strictly increasing self-map of their ordinal numbers. Above a higher threshold covering both actual paths through V it restricts to an increasing bijection of the corresponding subset onto itself. It fixes that subset pointwise. The subset is unbounded. An increasing map fixing its endpoint must send the finite prefix ending there onto itself, so every position is fixed. Thus the first retained position projects to the first retained position. The first positive time of V projects no later. Its label is bounded by the maximum in this fixed prefix of X. Take the maximum over the finite pool.

[Alignment](../weak/Align.lean) · [Order lemma](../trace/Rigidity.lean) · [Visit argument](../weak/Visits.lean)

---

## 6. Detecting a target at any fixed address

**J(b,X) is finite.** Otherwise infinitely many indices occur as foci somewhere in X's run by pullback. Those never hit belong to one argument. Indeed compare any two at the later time. Both are still pending in the same unique slot. That argument has finite rank. So W(X) is unbounded and every V has positive labels by alignment. For any initial focus i at V the first positive label exceeds i by Section 4. This contradicts Section 5.

**Lift.** Choose t(b) above all indices in J(b,T) for T in D(b). Put i in G(X) if i belongs to J(b,X) and i ≥ t(b) for some b. This set is finite since pools containing X contribute nothing. Membership pulls back by prepending a path. For a move at c and i ≥ max(t(c),L(c)), push the move along the witnessing path through V to R. The focus survives. The pool path now has budget max(b,c) and its cutoff is still met. Thus G is a rank.

**Markers.** With U dark and h non-dark put

    P₀ = U h U,     Pᵢ₊₁ = Pᵢ h,     Z = U U U,     Mᵢ = Z Pᵢ.

Each Mᵢ deletes to Z. The codes Pᵢ are dark and no two have a common reduct. Their last applications persist. No h can be deleted, and U h fails Q₁ because its final h persists. Peel matching final h arguments until a dark U would have to join a non-dark h. Thus the indices i for which T and Pᵢ have a common reduct form a rank at T. Confluence gives at most one such i and preserves membership under any reduction.

For any one-hole C, reduce C[Mᵢ] to a focused term Yᵢ with fixed exit E, for all large i and fixed rank and slot. At the hole use the deletion hit at k = 0. When appending a, delete it if E a permits deletion, which agrees with Yᵢ a. Otherwise increase k by one. When forming a Yᵢ, lift using V = Yᵢ and R = E as its own pool source. For all large i this puts i in G(Yᵢ), hence pending at zero in a Yᵢ. Update E by the same application in both retained cases. One last lift with this fixed exit forces all large reachable indices into a finite rank at the source, by pullback.

Each marker translates a closed tree. If the pattern has several holes, delete all but one copy to Z before applying this bound to the resulting fixed one-hole context. Section 2 supplies U, and any positive arity supplies h. This contradiction completes the proof.

[Markers](../weak/Shield.lean) · [Transfer](../weak/Nonerasing.lean) · [Statman](https://tlca.di.unito.it/opltlca/problem10.pdf) · [Peng, original result and projection, §8](https://hexagonmath.org/pdf/2612.01327v1#page=18)
