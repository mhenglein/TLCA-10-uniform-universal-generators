# Finite factors in weak reduction

K K B reduces to K for every B. What if one source must first reach K K B at a fixed place? Then only finitely many B are possible up to conversion, even if the left side can vary.

**Theorem 1.** Fix finite SKI terms X and Z and a one-hole applicative context C. There is a finite list L such that whenever

    X ↠ C[A B]     and     A B ↠ Z,

each of A and B is convertible to a member of L. The terms and context may be open. There is no normalization hypothesis. For example, the arguments S, K S, K (K S), … are distinct normal forms. Hence only finitely many can occur as B with the same X, C and Z, even if we choose A separately each time.

Here ↠ means zero or more forward contractions anywhere in a term. Application associates left. The rules are K a b → a, S a b c → a c (b c) and I a → a. Conversion means having a common reduct, by confluence. The conclusion always uses SKI conversion, even if the first path uses SK alone. The list is existential.

[Statman](https://tlca.di.unito.it/opltlca/problem10.pdf) asked about a fixed context receiving every closed term. [Peng, §8](https://hexagonmath.org/pdf/2612.01327v1#page=18) ruled this out for weak SK and SKI by bounding a particular family of markers. We prove a uniform version of Theorem 1 that recovers his bound. Theorem 2 transfers the obstruction to finite recursive systems. For example, if one rule drops an argument and another takes two arguments, uniform generation is impossible even with repeated holes.

## 1. Two ways to meet a finite pool

We use the [rank proof](../negative/README.md), especially its Sections 1–4. Start D(0) with S, K, I. To form D(b+1), retain D(b), add variable b and all applications of two members of D(b). A cheap move at b contracts disjoint redexes whose arguments are reducts of members of D(b). Every finite path has some budget. Read ⇒ and ⇐ as cheap paths at b, and ↠ and ↞ as unrestricted paths. Each arrow points from input to result. Each right side below means that the indicated paths exist for some u in D(b) and some term v.

    Source(b, t)     iff     t ⇒ v ↞ u,          Exit(b, t)     iff     t ↠ v ⇐ u.

Either join gives conversion to a member of D(b). Source persists under reduction by pushing the cheap path along the reduction. Exit persists when we prepend reductions.

A rank F gives a finite set F(t) of natural numbers at each term t. Require F(v) ⊆ F(t) if t ↠ v. Also require a threshold L(F,b) above which every index in F(t) survives every cheap move at b. Let s(F,b) be one plus the maximum of L(F,b) and all indices in F(u) for u in D(b). If Source(b,t), all indices of F(t) are below s(F,b). Any larger or equal index would survive to v and pull back to u.

[Join definitions](../weak/BoundsExt.lean#L10-L17) · [Theorem 1](../weak/Factors.lean#L168-L177) · [Previous paper](../negative/ranks.pdf)

---

## 2. A uniform bound on observations

**Criterion.** A family has a common source budget if and only if every rank has bounded indices on the family, with a bound allowed to depend on the rank.

One direction is Section 1. Conversely let E(t) consist of i for which Source(i, t) fails. This is finite by exhaustion and pulls back by preservation of Source. At i ≥ b, a b-move can be prepended to an i-path. Thus a failure at the source remains a failure at the target. If every index of E is below N on the family, then Source(N,t) holds throughout it.

Read y as an atom followed by n arguments. A head step contracts the shortest saturated prefix, consuming r arguments. Its untouched suffix has length n−r. For k ≥ 0 let O(k,y) contain the argument with exactly k others to its right, if present. Also include all arguments consumed by the head step if it exists and n−r ≤ k. For instance O(1,S a b c d) contains a, b and c. A **focus** at i for F,k means i ∈ F(a) for some a in O(k,y).

**Lift lemma from the rank proof.** For F,k there is a rank G and a cutoff t(F,k,b) such that Exit(b, y) and a focus at i ≥ t(F,k,b) in y imply i ∈ G(y). Take y itself as the intermediate term in the definition of visits, with v and u from Exit as endpoint and small source. Use the cutoff from Section 4 of the rank proof.

**Slot bound.** Fix b, d and k. Suppose Source(b, X), X ↠ C[y], Exit(b, y), and C has depth at most d. Each sibling along its hole path must also satisfy Exit at b. There is one N depending only on b, d and k such that Source(N, a) holds for every a in O(k,y).

Reduction gives Source(b,C[y]). Using this and the exit and depth conditions, bound focus indices at y for any F by i < B(F,b,d,k). Induct on d. Write G for the lift of F at k. At depth zero y = C[y]. Either i is below the cutoff, or i ∈ G(y) and Section 1 bounds it. Thus we can take B(F,b,0,k) = max(t(F,k,b), s(G,b)).

For depth at most d+1, keep the zero case. Otherwise remove the innermost layer, filled by y, and call it w. Both y and its sibling s have Exit at b, so w has Exit at b+1 by combining the joins. All remaining hypotheses persist at b+1.

For w = y s the observed argument lies in O(k+1,w) since the suffix gains one argument. For w = s y, either i < t(F,k,b) or the lift gives i ∈ G(y) and y lies in O(0,w). By induction we may therefore use

    B(F,b,d+1,k) = max(B(F,b,0,k), B(F,b+1,d,k+1), B(G,b+1,d,0)).

Take N = B(E,b,d,k). If Source(N,a) failed for any a in O(k,y), then N would belong to E(a) and give a focus at N, a contradiction.

**Fixed slot corollary.** Fix X, C, Z and k. In X ↠ C[f t q₁ … qₖ] with f t q₁ … qₖ ↠ Z, the t range over finitely many conversion classes. Take b containing X, Z and all siblings. The filling has Exit at b. Its observed arguments include t, so each t joins a member of D(N). Even f and the q's can vary.

[Rank criterion](../weak/BoundsExt.lean#L92-L102) · [Layer induction](../weak/BoundsExt.lean#L125-L150) · [Slot bound](../weak/BoundsExt.lean#L168-L186)

---

## 3. Why the function is bounded too

Under the slot bound's hypotheses, fix k. When present, the prefix obtained by removing the last k arguments from y belongs to finitely many conversion classes. For y = A B this gives A at k = 1. The slot bound gives B at k = 0. Take b containing X, all siblings and Z. The union of both finite lists proves Theorem 1.

Follow y ↠ v from Exit. Each intermediate w is reachable inside C and still has the same exit witness. Thus the slot bound covers O(k,w) with one N along every such path. Raise N to at least b.

**One step.** Cut w before its last k arguments. We show by induction on k that a step preserves the prefix up to reduction or the old prefix has a representative in D(N+2). For k = 0 the entire term reduces. Otherwise write w = u t. A step in t leaves the prefix unchanged. For a step in u apply induction at k−1. All observations there are covered, since O(k−1,u) lies in O(k,w).

Only a root contraction remains. It consumes all arguments, so all belong to O(k,w). Their classes meet D(N) by Source. For S a b′ c → a c (b′ c) the old prefix is S a b′, S a or S for k = 1, 2 or 3. If a and b′ join representatives p and q, then S a b′ joins S p q in D(N+2), and S a joins S p in D(N+1). A K step gives K a or K by the same argument. An I step gives I. No longer cut exists in these cases.

**Along the path.** Apply the step result successively. If a representative is found it represents the initial prefix too, by conversion. Otherwise the prefix reaches a subtree of v. We claim that every subtree along the cheap path u ⇒ v, starting in D(b), is represented in D(b+1).

Induct on the moves. Each pool is closed under subtrees by construction. Unchanged nodes retain their representatives and rebuilt ancestors stay convertible to the old ones. K and I return old subtrees. In S p q r → p r (q r) the root keeps its class. The new children p r and q r are represented in D(b+1) because p, q and r are reducts of members of D(b). Their proper subtrees already existed. Disjoint contractions make these changes independently. This proves the claim and the prefix bound.

**Comparison with Peng.** Call a term controlled by a finite list if every subtree is convertible to an entry. For fixed list, controlled terms satisfy both joins at one budget. Here we adapt Peng's finite replacement argument (Lemma 8.1).

Choose a conversion via a common reduct from each application of two entries to each convertible entry. Do the same for atoms, of which at most one is convertible to each entry by normality. A single budget covers all these finite paths and the list itself. Replace subtrees from the bottom up by matching entries. Each replacement uses cheap conversion in context. Cheap moves have the diamond property by the disjoint contraction square in the rank proof. Hence each cheap conversion supplies a cheap join.

Thus one finite list covers both factors for all controlled X, siblings and Z at bounded depth. Take A = K K, B = Pᵢ, Z = K, with P₀ = S and Pᵢ₊₁ = K Pᵢ. Enlarge the control list by K. The Pᵢ are distinct normal forms. This recovers Peng's Theorem 8.2.

[Prefix transport](../weak/Factors.lean#L81-L122) · [Spine bound](../weak/Factors.lean#L124-L155) · [Finite control](../weak/Controlled.lean#L108-L148)

---

## 4. The exit must be local

Put J = S K K, B = S (K S) K, H = S (S (K B) (S J J)) (K K) and M = H H. Then J x ↠ x and B f g x ↠ f (g x). One S step on H H gives two parts. The first reduces to B (H H), the second to K. Thus

    M t ↠ B M K t ↠ M (K t),     so     M S ↠ M Pᵢ     for every i.

The right arguments Pᵢ are pairwise inequivalent. Any two terms M Pᵢ join by confluence, yet the entire family has no common reduct by Theorem 1 with the bare hole. Put them instead under K K. Every K K (M Pᵢ) is reachable from K K (M S) and reduces to K. A fixed exit outside the observed application cannot replace its own exit. At the outermost application even this normalizing example has infinitely many syntactically different right arguments, all convertible.

## 5. Finite recursive rules

Take finitely many symbols. Each has one rule f x₁ … xₘ → r at its specified arity m ≥ 0. The parameters are distinct. The body is a finite application tree of symbols and parameters, with repetitions and omissions allowed. It may call any head, including f. Contract at any position. There is no pattern matching on the arguments.

**Theorem 2.** Under either condition below there is no pair X, C such that X ↠ C[t] for every closed t. Here C is a fixed application tree with any positive number of holes, all filled by t. Both X and the fixed parts of C may be open.

**(a)** Some closed p satisfies p x y ↠ x for all arguments, including open ones.

**(b)** Some head has arity at least two and some argument can be erased. That is, there exist a fixed closed f, fixed closed trailing arguments q₁,…,qₖ and one Z such that f t q₁ … qₖ ↠ Z for every closed t. Any unused parameter gives such erasure. Fix all other inputs to a symbol. Apply the head to all inputs before the omitted one to form f. The later inputs form the list q₁,…,qₖ. The instantiated rule body ignores t, giving the same Z each time.

A single rule P a b c → b satisfies (a) with p = P P. The rules F a b → G (a b), G x → F G G satisfy (b) with f = G and no trailing arguments. In this F/G system, both right sides start with a symbol. Every step preserves a symbol at the head of a symbol-headed term. A closed p therefore cannot expose a variable x in p x y, so (a) fails here.

With the single nullary rule D → D D, induction generates every closed tree from D. A leaf takes no steps. For an application, expand D once and generate each child independently. This includes every target in the nontrivial context [ ] D.

**Abstraction in weak SKI.** To abstract a variable x from t, use I for x, K t for any other atom t, and S ([x]u) ([x]v) for t = u v. Thus ([x]t) a ↠ t[a/x]. The two atomic cases follow by I and K. The application case follows by S and induction in the two children. Abstract a list of variables from last to first to accept arguments in list order.

[Counterexample](../weak/Boundary.lean) · [Rules](../weak/Compiler.lean#L6-L42) · [Erasure](../weak/Signatures.lean#L159-L193) · [Examples](../weak/Examples.lean)

---

## 6. Simulating rules and separating targets

Let T preserve variables and applications. To define T(j) for symbol j, number the symbols 1 through n. In each rule body replace every symbol h by yₕ y₁ … yₙ using fresh variables. Abstract over the rule parameters to get a function f. Before abstracting over the y's, wrap f as follows.

Write H(f,t) = S (S (K K) f) t. Its tag is the final argument t. We have H(f,t) a ↠ K (f a) (t a) → f a. For arity at least two use H(g,S) in place of f, where g abstracts a from H(f a,K a). Thus

    H(g,S) a b ↠ g a b ↠ H(f a,K a) b ↠ f a b.

Otherwise leave f unchanged. Abstract over y₁,…,yₙ last, outside all parameter abstractions and any wrapper. This gives the finite code Bⱼ. Define T(j) = Bⱼ B₁ … Bₙ.

**Simulation.** If u → v then T(u) ↠ T(v). At a rule, supplying the code vector substitutes Bₕ for yₕ, so each symbol reference becomes exactly T(h). Strip the wrapper on the first two arguments when present. Parameter abstraction gives the translated rule body with translated arguments substituted. This is T(v) by induction on that body. For arity one there is just one substitution, for zero the code vector already gives T(v). A step in either child follows by induction using compatibility.

**Separation in (b).** For a head j of arity at least two put t₀ = j and tᵢ₊₁ = j tᵢ. By the code construction T(t₀) reaches an H with tag S. That of tᵢ₊₁ reaches an H with tag K T(tᵢ). If translations join, their displayed forms join by confluence. Every reduct of S u v has form S u′ v′ with v ↠ v′, since S lacks its third argument. Thus their tags join. Likewise every reduct of K a has form K a′ with a ↠ a′. The zero tag cannot join a successor tag. Two successor tags can join only if the preceding translations join. Induction gives equal indices.

**Separation in (a).** Put t₀ = p and tᵢ₊₁ = p tᵢ. If two successor translations join, apply both to T(p). Projection by simulation gives a join of their predecessors. If T(p) joins T(p tᵢ), apply both to x then y. Simulation of the projection law gives

    T(p) x y ↠ x,          (T(p) T(tᵢ) x) y ↠ T(tᵢ) y.

In the second path y is outside the projected application. Thus x would join T(tᵢ) y. Fix y and vary x between two distinct variables, impossible by normality. Again the indices must agree.

**Conclusion.** In (a) take f = p p with no trailing arguments and Z = p. In either case the generator must reach its pattern filled with each closed f tᵢ q₁ … qₖ. Translate these paths. Reduce all copies except one to T(Z), always retaining the same position. This gives one fixed context. The retained application also reduces to T(Z), so the fixed slot corollary bounds the classes of T(tᵢ), a contradiction.

[Simulation](../weak/Compiler.lean#L192-L228) · [Tags](../weak/Signatures.lean#L56-L88) · [Repeated holes](../weak/Signatures.lean#L106-L193) · [K law](../weak/Signatures.lean#L196-L235)
