# How much choice does SKI need?

**Working paper.** Keep the usual weak rules of S, K and I. Let the input be a closed ordinary SKI term M. Add Z with either of the following rows. The vertical bar gives a fresh choice at each use.

    Z → M K | M (K I)           or           Z x → M K x | M (K I) x

**Results.** In either family one hole, repeated holes and every prescribed positive count agree on each input. They are Σ⁰₁-hard and in Σ⁰₃. The exact degree remains open here. Direct generation with no surrounding context is Σ⁰₁-complete. Even when direct generation always fails and M is already idle at the head, there is a subfamily on which both context questions are exactly as hard as halting.

**Convention.** Work with finite binary trees. Application associates left. Any redex can contract. The ordinary rules are S a b c → a c (b c), K a b → a and I a → a. A closed target t may contain redexes and Z, even an unapplied unary Z. We seek X and one fixed pattern C with X →* C[t] for every closed t. All distinguished holes receive t. We allow open X and fixed parts. The path is forward, possibly empty, with literal equality at the end. A fixed extra sibling enforces a nontrivial root. The direct test asks for a closed X reaching every t itself.

[Statman’s TLCA 10](https://tlca.di.unito.it/opltlca/problem10.pdf) concerns the standard calculi. [Peng, Theorem 1.3](https://hexagonmath.org/pdf/2612.01327v1#page=2) answered it. The competing rules here are an extension. A freely chosen four-letter alphabet with other rules is a different restriction.

**Why the hole count disappears.** Suppose X works for a pattern with at least one hole. Pick one occurrence once. Ask for K K t in every hole. Reduce the other copies to K. Leave this occurrence untouched. The new fixed pattern has one designated hole, inside K K □. For example, from C[u] = u u we get (K K t) K. In fact the same source can deliver an ordered tuple of any prescribed number of independent closed targets. Insert their right-associated application in the remaining hole. Using equal entries realizes every count. This argument works with any fixed one-hole W taking closed inputs to closed terms with one common reduct.

[Pattern definitions](../weak/Choice.lean#L25-L54) · [Same source and counts](../weak/PlugOnce.lean) · [Original two rows](../choice/choice.pdf)

---

## 2. A finite way to stop

Suppose closed b and r satisfy both paths below on one free variable v. This test is sufficient.

    b v →* v               b v →* r

Any closed argument can replace v. At the current output t with continuation k, use b (K k) t. The first path lets the search continue at k. The second leaves r t. It does not matter whether r ever returns a value. We now construct the search so that all outputs, including unreduced applications, are available in this way.

Write λ for ordinary SKI bracket abstraction. Use [x]x = I, [x]a = K a for constants and [x](u w) = S ([x]u) ([x]w). Application to z reduces to literal substitution, by induction. Z counts as a constant. No reduction under a binder is needed.

A list L is a fold. Given a callback c and a tail k, the elements t₁,…,tₘ give c t₁ (… (c tₘ k) …). Use the following closed terms.

    L₀ = λc k. c K (c S (c I (c Z k)))        H = λc a d k. c (a d) k
    G = λl c a k. l (H c a) k        Grow = λl c k. l c (l (G l c) k)
    Lₙ₊₁ = Grow Lₙ        C = λt k. b (K k) t
    D = λd l. l C (d d (Grow l))        X = D D L₀

Level zero visits the four atoms. Each new level first visits the old list, then visits all pairs from that list, emitting their applications. Specifically G calls the inner loop with a fixed left child a. H combines a with the current right child d. Thus the callback can skip everything, or reach any selected element with some tail. Induction on the level proves this by skipping the preceding elements and the preceding inner loops. Induction on trees gives each tree by its height. The first part of Grow keeps it at all later levels too.

From D D Lₙ, unfold once. Skip the whole level to get D D Lₙ₊₁, or go to t and stop at r t. For instance at level one, choose the pair Z,I and stop at r (Z I) before using either rule of Z. This proves the result with one fixed closed source and one fixed context.

[Open test and substitution](../weak/Splice.lean#L12-L42) · [Fold proof](../weak/Splice.lean#L85-L153) · [Generator](../weak/Splice.lean#L161-L192)

---

## 3. A choice with no direct generator

Define δ = S I I, Ω = δ δ, and E f a = S f (K a). Put M = E (E I I) (K Ω). Then M b →* b I (K Ω). Thus M K →* I and M (K I) →* K Ω. We have the test of Section 2 with b = Z and r = Ω. For clarity, in the unary system the prefix Z (K k) consumes only K k. The last argument t stays outside.

    Z (K k) t → M (K I) (K k) t →* K Ω (K k) t → Ω t

The other choice gives I (K k) t →* k. The same paths use the nullary choice under application. In contrast **no term can reach both K and S**.

Call an ordinary term dark if none of its reducts is idle, meaning free of redexes on the left spine. Darkness persists under reduction and further application. Indeed a dark function cannot supply any proper head prefix of a root redex. Darkness also pulls back along a path by confluence, since idle heads stay idle. Ω is dark. Every reduct has two sides each equal to δ with zero or more I wrappers. Removing a wrapper keeps this shape, and contracting S when the left side is δ creates two wrapped copies of the right side. The head always has a step.

**Projection.** Work first with nullary Z. Replace Z by the first alternative M K. When Z takes the second alternative, hide the inserted closed subtree and keep its old image. Allow any image for a hidden block. A block must be ordinary and closed, and either dark or reducible to K d for dark d. This includes the second alternative before it has done any work. The condition persists by confluence since K d can only reduce inside d.

Internal steps disappear. External ordinary steps project as usual, copying or discarding images as needed. A hidden block cannot supply K, S, I or a partial S prefix of a crossing redex. Those prefixes are idle and cannot join K d. The remaining possibility is K u applied to an outside argument. Then u is dark by confluence. Hide the surviving u with the image of the whole application. Thus a projected path always exists. Neither K nor S can be hidden. Reaching both would contradict ordinary confluence. Each unary step is allowed on the nullary reading, so the same exclusion follows.

**A stronger obstruction.** Suppose all alternatives are closed ordinary terms, each dark or reachable from one ordinary term a. Replace Z by a. Retain dark blocks only, with image a, and record their origins. No crossing is possible. An ordinary choice projects by reducing a. We use this on the next page.

[Loop invariant](../weak/Gate.lean#L20-L68) · [Projection and separation](../weak/SpliceStrict.lean) · [Mixed projection](../weak/Mixed.lean)

---

## 4. How the halting problem enters

For fixed ordinary SKI source and one-hole context, the indices j of reachable markers K K (Kʲ S) are bounded. Here Kʲ means nesting. We use the [rank proof](../negative/ranks.pdf) following Peng’s Section 8. In the last projection, if a hidden block covers the chosen position, apply the bound to its recorded source and the remaining address. Otherwise the marker survives unchanged. Its subtrees all have idle reducts. Each fixed sibling has finitely many images, since each hidden part is replaced by a. Take the maximum of the finitely many bounds. Thus the mixed case has no generator.

**Machine lemma.** Effectively form a closed T from a two-stack program and configuration. On halting T reaches I. Otherwise T is dark. Use the [dispatcher](../choice/choice.pdf) with the two resulting Boolean answers both applied to I and I. A dispatched transition begins with an S head step, followed by an ordinary path to the next configuration. This includes swap, push and both pop cases.

Here is why arbitrary internal steps cannot fake termination. If some ordinary reduct is idle, the deterministic head computation stops in finite time by head projection. A bound n on that time cannot increase under any reduction. In the [alignment lemma](../negative/README.md) each head time j after one disjoint move matches a time p(j) ≥ j before it. At that time an available head step after the move requires one before it. Stopped states repeat. Hence n still bounds the new time. Iterate along the path. At each nonhalting instruction the first head step now strictly decreases this bound. Infinite runs therefore have no idle reduct.

**Apply the lemma.** Taking M = T gives direct generation on halting by the [finite menu](../weak/Gate.lean#L80-L141) and the unary version. Divergence excludes even a context by the mixed obstruction. More sharply take M = E (E I I) (T (K Ω)). Its head is idle. The first alternative reaches I. The second reaches K Ω on halting and is dark otherwise. Section 3 excludes direct generation throughout, while Sections 2 and 3 make context generation equivalent to halting.

The [two-stack simulation](../degree/details.pdf) uses fixed-width tape blocks and finite control. Tape coding and the hierarchy bounds here use ordinary mathematics. Thus ordinary halting hardness applies. Direct generation is enumerable by checking paths to the four atoms and to X X, sufficient by tree induction. For context generation we still have ∃ X,C ∀ t ∃ finite path. We have no converse to Section 2 and no matching third-jump lower bound on these SKI rows.

[Head time](../weak/SharpStop.lean) · [Machine lemma](../weak/SharpMachine.lean) · [Both reductions](../weak/Sharp.lean) · [Idle family](../weak/Mixed.lean)
