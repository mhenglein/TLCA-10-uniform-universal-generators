# Three choices suffice for the lambda cases of TLCA 10

An alternative to Section 7 of [Xuyang Peng's paper, version 1](https://hexagonmath.org/pdf/2612.01327v1#page=15). Peng proved [TLCA 10](https://tlca.di.unito.it/opltlca/problem10.pdf). This note changes the construction of the lambda witness. It makes no priority claim and does not change the separate impossibility proof for weak SK and SKI.

**Result.** One closed term M with a single initial β-redex satisfies, for every closed lambda term N,

    M ↠β (λz.M) N →β M.

The same paths work for βη. Every β-reduct of M returns to M. The target may contain redexes. We use full reduction, including under binders, and identify bound-variable renamings.

## Example

Start with an empty stack. Push S, push K, join, push K, join. The stack now holds (S K) K. This term reduces to the identity λx.x. The five instructions fit at level six. The same level also handles every other SK tree with at most five nodes. For the target (λx.x)(λx.x), run those five instructions twice, join, and reduce each copy separately. Leave the outer application alone.

## The construction

Applications associate to the left. S and K denote their usual lambda terms. Z ignores its first argument. P pushes a value. The operation s (B P) takes the top two values b, a in that order and replaces them with a b.

    S = λa b x. a x (b x)       K = λa b. a       Z = λs r. r
    P = λv t c. c v t           B = λp v b. b (λu t. p (u v) t)

In particular (P a s) K ↠ a, and (P b (P a s)) (B P) ↠ P (a b) s. No reduction inside a b is needed.

Define Φ as a template, with fresh s and r. Substitute the displayed arguments directly into its body.

    Φ(k,p,b,h) = λs r. h (p S s) (h (p K s) (h (s (b p)) (k r (s K))))
    D = λd k p b h. h K (d d k p b Φ(k,p,b,h))
    F = D D K P B              M = F Z
    H₀ = Z                     Hₙ₊₁ = Φ(K,P,B,Hₙ)

**Reach a level.** Inductively Hₙ ↠ Z. In the successor case reduce the three copies of Hₙ to Z under the binders. Each call then returns its second argument. This leaves K r (s K), which reduces to r. Five head steps give F Hₙ ↠ Hₙ K (F Hₙ₊₁). Thus M reaches F Hₙ for any n, and F Hₙ reduces back to M.

**Select a branch.** Say that level n can emit t on stack s if Hₙ s r ↠ K r t for every r. At any positive level reduce each of the three function copies to Z. The calls then expose K r (s K), so we can emit any reduct of s K. If level n can emit t on one of the three successor stacks, level n+1 can emit t on s. Skip the calls outside the chosen one. Inside that call, use its emission property with the entire remaining expression as its return argument. This gives K (remaining expression) t. Skip the remaining calls and reduce K r (s K) to r. The result is exactly K r t. This step uses only ordinary β-reduction.

**Build a tree.** Each S or K leaf costs one push. An application costs its two subtrees followed by one join. By induction on the tree, an SK tree w with m nodes can be built on top of any stack in m choices. One further level reads the result. Thus for every n > m, F Hₙ can reach (λz.M) t for every reduct t of w. Indeed in Hₙ K (F Hₙ₊₁) use the initial stack K and emit t. Reduce the return argument of K (F Hₙ₊₁) t to M and contract K M once. The parameter z is fresh because M is closed.

**Cover all targets.** Peng's directed bracket abstraction gives a tree w reducing to each closed N. Choose n = size(w)+1. This proves the forward path. The root contraction returns to M. This size counts branch levels only. The template triples its previous level, so it gives no linear bound on term size or running time.

**Recurrence.** The only initial redex is D D. After its contraction the rest of the first unfolding reaches Z K (F H₁), which returns to M. Hence the complete parallel development of M returns to M. Peng's general recurrence lemma now applies. We claim recurrence for β only.

## Verification

With Git and the Lean 4.36.0 distribution on PATH, run `./verify.sh`. The script fetches [Peng's pinned source](https://github.com/Galuisss/double-fixed-points-and-uniform-universal-generators/tree/075d307f1acc50eb6585c66221867a56ddab7cd6), builds the required modules and checks the exported proof dependencies with Lean and Nanoda.

- [Branch.lean](Branch.lean) proves `Branch.sharedStage` and `Branch.cycle`. It uses Peng's lambda syntax, reduction library and directed bracket abstraction. It imports neither his generator nor his enumeration module.
- [Check.lean](Check.lean) gives `Branch.both` in Peng's context and βη definitions. It imports the comparison library and uses the general lemma `Uniform.recurrent_of_dev`.
- [Verification log](../results/branch.log) records the axiom audit and replay results.

The proof reuses Peng's erasing cycle idea and stack representation. The change is to allow β-reduction to select the stack instructions directly. No natural-number code, increment routine or program interpreter appears in M.
