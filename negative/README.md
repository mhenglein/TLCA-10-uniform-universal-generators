# A rank proof for weak combinatory logic

**Theorem.** Fix a finite SKI term X and any finite one-hole context C. Put
P₀ = S, Pᵢ₊₁ = K Pᵢ and mᵢ = K K Pᵢ. Only finitely many i satisfy X ↠ C[mᵢ].

The point is to give the hole a number that cannot increase in a reduction. The number can depend on C. We will make it tend to infinity on C[mᵢ]. All these terms have the same one-step exit C[K].

[Xuyang Peng](https://hexagonmath.org/pdf/2612.01327v1#page=18) proved the negative answer. We retain his markers and the idea of projecting head computations at a fixed argument position. The argument below uses ranks on terms and small ancestors of contractions. It needs neither a finite replacement theorem for conversion classes nor a comparison of two event counts.

## 1. Cost and rank

Use finite application trees on S, K, I. Applications associate to the left. At any position contract K a b to a, S a b c to a c (b c), or I a to a. Write ↠ for zero or more such steps. We may replace free variables uniformly by S, since every step survives and the markers are closed.

A step is **cheap at b** if its redex has the same rule as some redex of at most b tree nodes and each current argument is a reduct of the corresponding argument in that small redex. Ignore everything outside the redex. Every finite path has some budget b. Cheapness is inherited by copies and by reducing inside arguments.

**Commutation.** If X → Y is cheap at b and X ↠ V ↠ R, we can complete the diagram

    X  ↠  V  ↠  R
    ↓     ↓     ↓
    Y  ↠  V′ ↠  R′

with both remaining vertical paths cheap at b. Mark the original redex. Commute its disjoint copies past the next horizontal step. Identical steps cancel. An inner step changes an argument of a marked redex and is copied or erased on the bottom. An outer step transports the marks in its arguments, possibly twice or zero times. A proper overlap outside an argument is impossible because every shorter prefix of a rule is unsaturated. This proves the claim by iteration. The same cases give a diamond for simultaneous disjoint contractions, by processing each outermost contraction and its disjoint inner ones. Tiling finite paths gives confluence.

The argument never assigns the old budget to a new redex. For example, after S a b c contracts, a marked redex in c occurs in both a c and b c with unchanged arguments. A newly formed redex at a c receives no mark.

A **rank** f assigns natural numbers to terms. It never increases along a step. For every budget b there is a threshold L such that a cheap step preserves f whenever the source value exceeds L. For the first rank give T value i+1 if T ↠ Pᵢ and 0 otherwise. The Pᵢ are distinct normal forms, so confluence makes this well defined and invariant.

## 2. Observe one argument position

Fix a rank f and a natural number k. Run the deterministic head computation. Write the term as its head symbol followed by its list of arguments. If the head has enough arguments, consume the required initial block and continue. Otherwise stop. Record a number whenever the original list has at most k entries after the consumed block. Count that suffix before flattening the result of the contraction. Record the largest f-value of the arguments consumed by that step.

If there are finitely many recorded steps, also record the f-value of the argument with exactly k arguments to its right if that slot is present after the last recorded step. With no recorded step use the initial state. This final argument stays there, since any further head step leaves more than k arguments unconsumed. If the slot is absent there can be no further step. Call the resulting finite or infinite word W(T). Use zero as the first value of the empty word.

**Projection.** For any path X ↠ Y, the positions of W(Y) embed in order into those of W(X), with each target value at most its matched source value. For paths cheap at b, one threshold depending only on f and b suffices for this very embedding to match all entries above the threshold bijectively, with equal values.

It suffices to consider a single step. Follow the head computation of X, marking copies of that step. The state on the Y side is obtained by contracting all current marks. If the head redex is marked, take the step on the X side alone. Otherwise all marks lie inside arguments, so the heads and list lengths agree. Take the step on both sides, transporting the marks. A run of skipped steps is finite because each removes one mark without copying another. A matched S step may duplicate marks. The claim about decreasing their number applies only to consecutive skips. A newly created head redex has no mark, so it is matched unless a marked redex is exposed at the head instead. This aligns the two computations even at termination. Each skipped step consumes arguments of a literal copy of the original redex, since a head step never enters a marked redex.

For the final slot, align the states just after the last recorded target step, skipping any marked head redexes first. In the absence of a recorded target step start at the beginning. If the target stops, the aligned source stops too. Otherwise the target always leaves the slot untouched. At alignment no mark spans that slot. While it waits, marks inside it stay inside, and marks in the prefix stay in the prefix. Thus a skipped redex cannot consume it either. This matches the final entries, including for infinite runs. Infinitely many recorded target steps already have infinitely many matches.

At a matched step, corresponding arguments differ by contractions of disjoint marks. This gives the inequality and preserves large values for cheap steps, including at the final slot. Skipped steps have bounded labels, since the original arguments are reducts of arguments from finitely many small redexes. Take the maximum of that bound and the threshold for f. Composition proves the assertion for paths.

## 3. The first value on a detour

[Lean proof of the order argument](../trace/Rigidity.lean). It encodes labels by their successors, reserving zero for unused positions.

Fix X and b. Consider all paths

    X ↠ V ↠ R     with     U ↠ R cheaply at b,   size(U) ≤ b.

**Claim.** The first values of W(V) are bounded. There is no budget on the path through V.

There are finitely many U. Fix U with a witness X ↠ R₀ and a cheap path U ↠ R₀. Project along those two paths. Above a fixed threshold H, the words of X and U agree after deleting entries at most H. Thus the same holds for X and every allowed R for this U, since U ↠ R is cheap. Choose H large enough for both comparisons.

If all entries of W(X) are bounded, projection suffices. Otherwise the common filtered word is unbounded. Project along the actual path through V. Above H this gives an increasing injection of the common word's positions into themselves, factoring through the filtered positions of V. This injection fixes an unbounded set of positions. Indeed the actual path has some finite budget, so above an even higher threshold it induces an order isomorphism of the same subsequence with itself. Each position of that subsequence is fixed, by its ordinal position there.

An increasing injection of natural numbers fixing arbitrarily late positions is the identity. Every initial segment ending at a fixed point maps bijectively to itself. Thus both factors are bijections on the filtered positions. For the map into X this follows from surjectivity of the composite, and then injectivity gives it for the other factor. The intermediate labels lie between equal endpoint labels. So the first value of W(V) is at most H or is the first value of that common filtered word. This proves the claim.

## 4. Turn the bound into another rank

Let gᵦ(X) be the maximum first value in Section 3, using zero for an empty set. Put

    t(b) = max { gᵦ(T) | size(T) ≤ b }       (empty maximum 0)
    g(X) = max ({0} ∪ { gᵦ(X) | gᵦ(X) > t(b) }).

Only b below size(X) can contribute. Prefixing a path shows that each gᵦ, and hence g, never increases under reduction.

Suppose X → Y is cheap at c. Take g(X) larger than both the projection threshold for c and every t(j) for j ≤ c. Choose an attaining b and path through V. Commute the step along the path as in Section 1. The first value at V exceeds the threshold, so it cannot be skipped, and it stays first with the same value at V′. The path from U to R′ is cheap at d = max(b,c). Thus g_d(Y) ≥ g(X). This value exceeds t(d), by the choice of b if d = b and by the cutoff if d = c. Hence g(Y) = g(X). We have constructed a rank.

In particular if Vᵢ ↠ R for one fixed R and the first values of W(Vᵢ) tend to infinity, then g(Vᵢ) tends to infinity. Take b = size(R), U = R and the empty cheap path. The single threshold t(b) is eventually exceeded.

## 5. Follow the hole

Induct on the number of right turns from the root to the hole. We construct a rank tending to infinity on C[mᵢ].

If there is no right turn, C[mᵢ] is mᵢ followed by k arguments. Use the first rank and this k. The first head step consumes Pᵢ and leaves k arguments, so its label is at least i+1.

Otherwise split at the first right turn. The term is A (D[mᵢ]) followed by k arguments. Apply induction to D and use the resulting rank with this k. An unrecorded step leaves a suffix of at least k+1 original arguments. This suffix includes D[mᵢ] unchanged, in the same position counted from the right. A recorded step leaves a suffix of at most k, so the first such step consumes D[mᵢ], even if it then erases or copies it. If there is no such step, the final entry records it. Either way the first value tends to infinity.

In both cases Section 4 applies with R = C[K]. This completes the induction. Every reduct of X has rank at most the rank of X, proving the theorem.

The proof excludes SK too, since the markers use only S and K and all SK steps are SKI steps. For a fixed positive number of identical holes, contract all copies of the marker except one to K. This leaves one fixed one-hole context. No conclusion uses convertibility in place of forward reachability.
