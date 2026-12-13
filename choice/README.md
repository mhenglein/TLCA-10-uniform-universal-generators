# Uniform generation with competing rules

**Theorem.** No algorithm decides which finite combinator systems admit a uniform universal generator. Even four symbols of fixed positive arities suffice. Only one needs two rules, and only those two bodies vary. If every symbol instead has arity zero (takes no arguments), a finite test decides the question. In this last class, one hole and repeated holes give different answers.

**Setting.** In [Statman’s question](https://tlca.di.unito.it/opltlca/problem10.pdf), one term must reduce to a fixed context filled by any closed target. [Peng, Theorem 1.3](https://hexagonmath.org/pdf/2612.01327v1#page=2) answers it for weak SK and SKI (no) and lambda β and βη (yes). We vary the combinator rules. For each symbol F fix an arity k and a finite, possibly empty list of rules F x₁ … xₖ → r. The arguments are distinct variables. The tree r uses only symbols, these variables and binary application. Each contraction substitutes the actual arguments in r. Choose a rule afresh at each contraction. As in weak CL, contract at any tree position. Write →* for zero or more forward steps. Application associates to the left.

**Single** asks for X and a fixed one-hole pattern C with X →* C[t] for every closed tree t. **Uniform** allows any positive number of holes, all filled by that same t. X and fixed subtrees can have free variables. We may require a nontrivial pattern in either case by appending the same sibling to both sides. **Bare** asks for closed G with G →* t for every closed t. The theorem holds for each test. We require the literal target, even if it contains redexes.

**1. A switch.** Keep K x y → x, S x y z → x z (y z) and I x → x. Given a closed SKI tree M, add one of the following two rows for Z.

    Z → M K  |  M (K I)         or         Z x → M K x  |  M (K I) x

Only the unary row makes all arities positive. Its two alternatives use x once each. K and S keep their usual erasure and duplication. If M →* I then Z a b can select either a or b. For instance, with the unary row the second choice gives M (K I) a b →* K I a b → I b → b. Put δ = S I I and B(u,f) = S (S (K Z) (K u)) f. Then B(u,f) a →* Z u (f a). Form

    D = B(K, B(S, B(I, B(Z, S δ δ)))),      G = D D.

Skipping each entry gives (S δ δ) D →* (D D)(D D) = G G. Selecting an entry gives the literal atom, including Z. Induction on t now proves Bare. For example, G →* G G →* Z (K I) by splitting the right copy once more. The two copies of G reduce independently. For a closed, nontrivial one-hole witness take G K →* t K.

In fact Bare is equivalent to the existence of a closed G reaching every atom and G G. Necessity uses G G as a target. Sufficiency is the same induction. Thus Bare admits a search for finite certificates, even though no total algorithm decides it. Section 4 explains why this certificate misses some generators with a fixed context.

[Definitions](../weak/Choice.lean)  ·  [Menu proof](../weak/Gate.lean#L75-L141)  ·  [Positive arities](../weak/UnaryChoice.lean#L88-L148)  ·  [Bare criterion](../weak/MachineChecks.lean#L6-L24)

---

## 2. A bound for divergent alternatives

A weak SKI tree is **idle** if no redex lies on its left spine. It is **dark** if no reduct is idle. Reducts of a dark tree stay dark. So does M a if M is dark. Indeed, the first contraction consuming the extra argument would need an idle partial head on its left. Until then the two components reduce separately, so the left spine remains active.

**Marker input.** Write P₀ = S, Pᵢ₊₁ = K Pᵢ and Wᵢ = K K Pᵢ. For each fixed ordinary SKI tree X and each fixed one-hole context C, the indices i with X →* C[Wᵢ] are bounded. Open terms are allowed. This is the [earlier marker theorem](../weak/Lift.lean#L96-L116), using the obstruction of [Peng, §8](https://hexagonmath.org/pdf/2612.01327v1#page=18). We use this stronger input, since mere failure of universality would not exclude a finite union of partial covers.

**Lemma.** Add a nullary Z with any finite list of closed, dark SKI alternatives. The same marker bound holds.

**Proof.** Work only with nullary Z. Initially no subtree is painted. When Z fires, paint the whole inserted tree with its origin. Maintain disjoint painted blocks, each an ordinary reduct of its origin. A step inside a block is ordinary by closed SKI purity and preserves the block. An outside redex cannot use a block as a proper function prefix, since such prefixes are idle. Thus its blocks are in arguments. Carry their labels along, duplicating with S or deleting with K as required. This proves the invariant by induction. Collapse each block and each Z to the same fresh variable. Internal steps and choices project to equality, outside steps to ordinary SKI steps.

Follow the hole address in C[Wᵢ]. If it meets a block, its origin reaches the fixed suffix of C at that address prefix, filled by Wᵢ. The suffix is pure SKI because the block is. Use the bound for each origin and each prefix. Otherwise no block lies in Wᵢ, whose subterms all reach idle. Every final block root then occupies one of the n nodes of C outside the hole path. Its position alone determines what to collapse. Even after arbitrary copying, at most 2^n sets of final positions are possible. With Z always collapsed, these give at most 2^n contexts and one fixed projected source X. Take the maximum of their bounds and the suffix bounds.

For repeated holes reduce all but one copy of Wᵢ to K. The remaining address is fixed. If M is dark, both M K and M (K I) are dark by the first paragraph. The lemma excludes Uniform for the nullary row. Every unary path is also a nullary path. At Z x contract just Z in the left child, keeping x outside the new block. Keep all other steps and outer contexts unchanged. Induction on path length transfers impossibility.

**A concrete obstruction.** Let Ω = δ δ. Every reduct is U V where each side is δ with zero or more wrappers t ↦ I t. The term δ is normal. A step within a side strips an I, while a step at the root with left side δ yields (I V)(I V). In all cases there is a spine redex. Hence Ω is dark. Any term reducing to Ω is also dark. This last inference uses confluence of ordinary SKI and the fact that reduction preserves idleness. An idle spine has a variable or too few arguments, so only arguments can change. An idle reduct and Ω could have no common reduct.

[Projection and bound](../weak/Inert.lean#L72-L211)  ·  [Repeated holes](../weak/InertTable.lean#L144-L171)  ·  [Unary inclusion](../weak/UnaryChoice.lean#L40-L64)  ·  [Loop](../weak/Gate.lean#L20-L74)

---

## 3. A classifier would reverse its own answer

**Coding.** Serialize a closed SKI tree t in prefix order using four letters for K, S, I and application. Let Q(t) be that word encoded as the closed SKI stack defined below. Represent a table by the fixed header of arities and row lengths followed by prefix trees for the bodies, with distinct tokens for parameters. Starting at nil, prepend one coded letter per input letter in reverse order. Set M = t Q(t). Its word is the application token followed by the words for t and Q(t), in that order. Insert this word into both fixed body templates from Section 1. All these string operations are computable. The algorithm reads the prefix word directly. It need never decode an SKI value. Composing these operations with any table decider gives a word decider.

**Diagonal.** If a total classifier existed for any one of the three properties, there would be a closed SKI reader J such that J Q(t) reduces to K on yes and K I on no for this table. Put E(f,a) = S f (K a), so E(f,a) x →* f x a. Now use the closed input

    F = E(E(J, Ω), I),          F Q(F) →* J Q(F) Ω I.

A yes answer gives M →* Ω, so M is dark and Section 2 rules out even Uniform. A no answer gives I and Section 1 gives Bare. This works for either row. No promise on M is assumed.

**From algorithms to stacks.** A finite control can halt with a bit, swap two stacks, push a letter onto the second, or pop it and branch by letter or empty. Swaps give access to both stacks. Start with the first empty and input on the second. Store the reversed left tape and the current cell with the right tape. Pop to read, taking blank on empty. To move right push the written letter onto the left. To move left push it onto the right, then transfer the previous left letter there, using blank if needed. Four letters plus blank suffice. For a larger alphabet move the input to the left stack, then push fixed-width binary codes back in reverse input order. Use the same bit order for each block and reserve a blank code. Finite control reads and writes one whole block at a time, interpreting underflow as blank.

**From stacks to SKI.** Abstract x by mapping x to I, other leaves u to K u and p q to S ([x]p) ([x]q). Induction proves ([x]e) a →* e[a/x]. Abstract from the last argument first. This yields selectors returning the argument indexed by state or letter j, and stack constructors with nil n c →* n and cons a r n c →* c a r. Q is the literal nested stack, with the first letter on top.

Choose H so H h q →* T(q) h by abstracting h and q in the expression that applies selector q to the instruction list and then to h. Match the order of arguments to the selectors. A configuration is H H q L R. Instruction T(q) takes h, L, R. To jump to j with stacks U,V it returns h h j U V. Swap and push just supply the appropriate pair. Pop applies R to two handlers, then to h,L. The empty handler takes h,L and returns h h j L nil. Given a,r,h,L the other returns h h (next a) L r using a letter lookup. Halt returns K or K I, ignoring all three inputs. Only forward simulation of halting runs is needed. Induction on the finite run proves the reader assertion, after supplying the initial state and empty first stack.

[Diagonal](../weak/Gate.lean#L143-L189)  ·  [Two stacks, p. 12](https://courses.cs.cornell.edu/cs4820/2025fa/handouts/turingm.pdf#page=12)  ·  [Code](../weak/Machine.lean)  ·  [Simulation](../weak/MachineRun.lean#L57-L103)  ·  [Controls](../weak/MachineChecks.lean)

---

## 4. Zero arguments give a finite test

Assume a nonempty alphabet and only nullary rules. An application stays an application, with its children reducing independently. A variable cannot generate a varying target. If a source is an application, its pattern cannot be the bare hole, since an atom is a target. Descend to any child of the pattern containing a hole and the corresponding source child. Iteration yields a **symbol** source. Its outputs are closed, so all fixed parts are closed.

Let U consist of all symbols and all subtrees of all rule bodies. For each t compute the profile P(t) = {u in U | u →* t}. Close a subset of U backwards by adding F whenever a body of F belongs to it, until stable. For a leaf t start with {t}. For the application t v start with the applications a b in U with a in P(t) and b in P(v), then close backwards. This gives a product on profiles. Indeed, the first application exposed after root steps is permanent. Conversely the root steps and two child paths suffice.

Close the leaf profiles under product. These are exactly the realized profiles by induction in both directions. If there are d such profiles, d ≤ 2^|U|. Generate actions on these d inputs from identity and all constants by pointwise product. Give identity count 1 and constants 0, adding counts up to a cap of 2. There are at most 3 d^d pairs. Only realized inputs are needed since the product preserves realizability. Identity represents a hole, a constant represents a fixed tree and product represents application. Hence every pattern has a generated pair, and each generated pair has a witnessing pattern. Accept if some symbol belongs to every output of one action of count 1 for Single or positive count for Uniform. For Bare check identity alone, since a bare source must already be a symbol. With no symbols, Single and Uniform hold vacuously and Bare fails.

**Strict differences.** Let A → AA | BB and B → AB | BA. The parity of B is preserved. Conversely, every tree is reached by its parity symbol. At an application use A for equal child parities and B for different ones, then apply induction. Thus A reaches t t for all t. A single hole changes parity between fillings A and B, impossible from any one source, even an open one. Instead let A → AA | AB | BA | BB and B → BB. Then A reaches every application, in particular A t. Choose each child as itself if atomic and A otherwise, and proceed by induction. No source reaches both atoms.

**Limits.** For unrestricted rules, enumerating finite certificates recognizes Bare. Its complement cannot also be recognized, as running both searches in parallel would decide it. For Single and Uniform we have the upper bound Σ⁰₃. Choose a source and pattern, then for every closed target require a finite checkable path. The [follow-up paper](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/blob/38dae9aa6ae5d5a26575c1ce216002fc517bb1c4/degree/README.md) proves this bound sharp.

**Verification boundary.** Lean proves the marker extension, the exclusion of a two-stack decider on explicit prefix inputs, the Single and Uniform ground criterion and both separations. Tape simulation, building the table, saturation bounds and the identity test for Bare are ordinary arguments here. The [executable](ground.md) is tested separately.

[Source descent](../weak/ChoiceGround.lean)  ·  [Profiles](../weak/ChoiceGroundProfile.lean)  ·  [Criterion](../weak/ChoiceGroundAction.lean#L79-L99)  ·  [Examples](../weak/ChoiceGroundChecks.lean)  ·  [Ground rewriting, p. 12](https://courses.grainger.illinois.edu/cs474/fa2021/fa2020Notes/TreeAutomata.pdf#page=12)
