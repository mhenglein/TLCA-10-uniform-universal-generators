# Finite factors in weak reduction

K K B reduces to K for every B. This puts no restriction on B by itself. But if the applications must also be reached from one fixed source at one fixed place, only finitely many different B are possible up to conversion. The same bound works when the left side varies too.

**Theorem 1.** Fix finite SKI terms X and Z and a one-hole applicative context C. There is a finite list L such that whenever

    X ↠ C[A B]     and     A B ↠ Z,

each of A and B is convertible to a member of L. The terms and context may be open. There is no normalization hypothesis. For example, the arguments S, K S, K (K S), … are distinct normal forms. Hence only finitely many can occur as B with the same X, C and Z, even if we choose A separately each time.

Here ↠ means zero or more forward contractions anywhere in a term. Application associates left. The rules are K a b → a, S a b c → a c (b c) and I a → a. Conversion means having a common reduct, by confluence. The conclusion always uses SKI conversion, even if the first path uses SK alone. The list is existential.

[Statman](https://tlca.di.unito.it/opltlca/problem10.pdf) asked about a fixed context receiving every closed term. [Peng, §8](https://hexagonmath.org/pdf/2612.01327v1#page=18) ruled this out for weak SK and SKI by bounding a particular family of markers. We prove a uniform version of Theorem 1 that recovers his bound. Theorem 2 transfers the obstruction to finite recursive systems. For example, if one rule drops an argument and another takes two arguments, uniform generation is impossible even with repeated holes.

## 1. Two ways to meet a finite pool

We use the [rank proof](../negative/README.md), especially its Sections 1–4. Start D(0) with S, K, I. To form D(b+1), retain D(b), add variable b and all applications of two members of D(b). A move at budget b contracts disjoint redexes whose arguments are each reducts of members of D(b). At fixed b write ⇒ for a finite path of such cheap moves, allowing zero. Every finite path has some budget. For some u in D(b) and some v, set

    Source(b, t)     if     t ⇒ v ↞ u,          Exit(b, t)     if     t ↠ v ⇐ u.

The double arrows restrict opposite sides of the two joins. Both conditions imply that t is convertible to a member of D(b). Source is preserved by arbitrary reduction, by pushing the cheap path along that reduction. Exit is preserved by prepending reductions.

[Join definitions](../weak/BoundsExt.lean#L10-L17) · [Theorem 1](../weak/Factors.lean#L168-L177) · [Previous paper](../negative/ranks.pdf)

---

## 2. A uniform bound on observations

A rank F gives a finite set F(t) of natural numbers at each term t. It shrinks under reduction, allowing equality. For every b, all sufficiently large indices survive forward under every b-move. Call this protection. The threshold depends only on F and b.

**Criterion.** A family has a common source budget if and only if every rank has bounded indices on the family, with a bound allowed to depend on the rank.

For the forward direction use Source(b, t). Large indices pass from t to v by protection, then back to u by pullback. The pool is finite. Conversely take F(t) to consist of i for which Source(i, t) fails. This is finite by exhaustion and pulls back by preservation of Source. At i ≥ b, a b-move can be prepended to an i-path. Thus a failure at the source remains a failure at the target. Bounding this rank gives the desired budget.

Fix k ≥ 0. Read t as an atom followed by arguments. The head step contracts its shortest saturated prefix, if one exists. A **focus** at i means i belongs to F on the argument with k others to its right, or on any argument consumed by a head step leaving at most k arguments. Count the untouched suffix of the input list. For instance S a b c d has a focus at k = 1 if i occurs in F(a), F(b) or F(c). Here c is also the argument with one to its right.

**Lift lemma from the rank proof.** For each F and k there is a rank G and a threshold t(b) such that Exit(b, y) and a focus at i ≥ t(b) in y imply i ∈ G(y). Indeed take y itself as the intermediate term in the definition of visits, with v and u from Exit as endpoint and small source. The visit bound and protection proof apply unchanged.

**Slot bound.** Fix b, d and k. Suppose Source(b, X), X ↠ C[y], Exit(b, y), and C has depth at most d. Suppose also that each sibling along its hole path satisfies Exit at b. All arguments observed as above have one common source budget.

Apply the failure rank from the criterion. An arbitrarily high test cannot survive the following procedure. Start at y. Appending a sibling preserves the focus with k increased by one. Prepending one uses the lift lemma, putting the old term in position zero with rank G. Either application raises the exit budget by at most one, by combining the two witnesses in the next pool. Lift again at the root. There are finitely many direction sequences of length at most d. Each fixes all thresholds and the final rank. The criterion bounds this rank at C[y], which still has Source at b. Choose N larger than all these bounds and thresholds. If any observed argument lacked Source at budget N, the failure rank would give a focus at N and hence the forbidden final test.

[Rank criterion](../weak/BoundsExt.lean#L92-L102) · [Layer induction](../weak/BoundsExt.lean#L125-L150) · [Slot bound](../weak/BoundsExt.lean#L168-L186)

---

## 3. Why the function is bounded too

Under the slot bound's hypotheses, fix k. When present, the prefix obtained by removing the last k arguments from y belongs to finitely many conversion classes. For y = A B this gives A at k = 1. The slot bound gives B at k = 0. For fixed X, C, Z take b large enough to contain X, every sibling and Z. This proves Theorem 1 once we establish the prefix assertion.

Follow the path y ↠ v witnessing Exit. The slot bound holds at every intermediate term since the path may be taken inside C and the remaining exit still works. Draw a cut just before the last k arguments. Steps within the prefix reduce it. Steps within the removed arguments leave it unchanged. The remaining case is a contraction strictly above the prefix on the left branch, crossing the cut. A crossing must consume at least one removed argument. The old prefix is then a proper initial segment of the contracting rule. Its only possibilities are

    I,     K,     K a,     S,     S a,     S a b.

Every displayed argument is consumed in this step, which leaves fewer than k trailing arguments. The slot bound applies. Application respects conversion, so the list gives finitely many classes. If no step crosses, the prefix reaches a subtree of v. Every subtree on the cheap path u ⇒ v at budget b has a representative in D(b+1). This holds initially by subtree closure. Rebuilt ancestors keep their classes. Only S creates new inner applications, p r and q r from S p q r, and their constituents have representatives in D(b). This proves the assertion.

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

**(b)** Some head has arity at least two and some argument can be erased. That is, there are fixed closed f and trailing arguments q₁,…,qₖ and one Z such that f t q₁ … qₖ ↠ Z for every closed t. Any unused parameter in any rule suffices, by fixing all other parameters to a symbol.

A single rule P a b c → b satisfies (a) with p = P P. The rules F a b → G (a b), G x → F G G satisfy (b) with f = G and no trailing arguments. No application headed by a symbol can expose a variable as its head, so (a) fails.

With the single nullary rule D → D D, induction generates every closed tree from D. A leaf takes no steps. For an application, expand D once and generate each child independently. This includes every target in the nontrivial context [ ] D.

[Counterexample](../weak/Boundary.lean) · [Rules](../weak/Compiler.lean#L6-L42) · [Erasure](../weak/Signatures.lean#L159-L193) · [Examples](../weak/Examples.lean)

---

## 6. Simulating rules and separating targets

Translate applications componentwise and variables to themselves. We need every rule to reduce to its translated right side. Weak SKI can abstract a parameter x. Use I for x, K t for any other atom t, and S ([x]u) ([x]v) for u v. Structural induction gives ([x]t) a ↠ t[a/x]. Repeat for several parameters.

Number the symbols 1 through n. Form a code Bⱼ for symbol j by abstracting first over its parameters, then over n additional variables y₁,…,yₙ. In the body replace every reference to symbol h by yₕ y₁ … yₙ. Translate j as Bⱼ B₁ … Bₙ. Applying the abstracted code to this vector reinstates exactly the translations, without recursive definitions of finite trees. This works also for nullary rules. The following wrapper is inserted after parameter abstraction, before abstracting the vector.

**Preserving partial applications.** Write H(f,t) = S (S (K K) f) t. Then H(f,t) a ↠ f a. For any arity at least two, replace its parameter function f by

    H(g,S),     where     g a ↠ H(f a,K a).

Such a g is obtained by abstraction. Thus H(g,S) a b ↠ g a b ↠ H(f a,K a) b ↠ f a b. Every source contraction is therefore simulated by forward steps, also under applications. With zero arguments the outer tag is S. With one argument a it is K a. A weak reduct of S u v retains both argument places, and a reduct of K a retains its one argument. Thus the translations of j, j j, j (j j), … are pairwise inconvertible for a head j of arity at least two. Indeed, if two translations join, so do their displayed forms by confluence. Compare their tags, strip matching K prefixes and repeat. S cannot join K a.

**Alternative (a).** Use p, p p, p (p p), … . The translated p obeys the projection law on translated arguments. Cancel matching p prefixes by applying to one more argument. If p and p a had convertible translations, applying each to x then y would make every variable x convertible to the translation of a y for fixed y. Two distinct variables cannot join.

**Conclusion.** In (a) use p p as eraser. In either case ask the generator for the erasing application with each separated term in the erasable slot. Translate the paths. Reduce all copies except one to the translated Z, fixing a single surrounding context. The remaining copy reduces to that same translated Z. The inserted term has exactly k arguments to its right, irrespective of the form of f. Section 2 at the fixed trailing count bounds the classes of the separated terms, a contradiction.

[Simulation](../weak/Compiler.lean#L192-L228) · [Tags](../weak/Signatures.lean#L56-L88) · [Repeated holes](../weak/Signatures.lean#L106-L193) · [K law](../weak/Signatures.lean#L196-L235)
