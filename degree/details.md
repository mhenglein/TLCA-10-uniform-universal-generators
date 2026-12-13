# Proof details for the degree of uniform generation

This appendix supplies the two inductions and the computable transformation used in [the paper](README.md). It uses only the rules displayed in Section 2. No assumption about a reduction strategy is needed.

## 1. Trees and quantifiers

An atom or a variable is a leaf. An application has two children. The signature has no typing or formation restrictions. Even if a symbol has arity one, a term can apply it to two arguments. Arity tells us the length of a left side. For example, D u v is the tree ((D u) v). It has no contraction headed by D because D has no bodies. A contraction in an argument is still allowed.

A pattern is a tree with some leaves marked as holes. A successful pair consists of one term X and one pattern C such that for every closed t, some finite forward reduction from X ends at the literal tree C[t]. Every marked position gets the same t. The three existence tests require exactly one marked position, an arbitrary positive count chosen with the witness, or a prescribed number h ≥ 1. Each count is fixed before t. A fourth convention requiring at least two is also covered.

The printer stack operation for an application can be checked directly. Starting with the right part on top, the four steps are

    Cell b (Cell a y) Join
      → Join b (Cell a y)
      → Cell a y (Take b)
      → Take b a y
      → Cell (a b) y.

So for each closed tree t and each stack y the printer can extend y by Cell t y. Induct on the tree, doing the left child before the right. Pay one token for each leaf and one per application. No contraction inside an already built piece is needed. Finish, take the chosen number i of increments, then begin. The top reduces to t. The other branch starts on i zeros. Each dispatched machine instruction acts on the canonical stacks by the displayed rules. A pulse applied to P v resumes with v. One applied to V gives U. If i is productive there is a finite run with more pulses than tokens. This gives one closed proper pair with source E V U and pattern D (H^i U) □.

For h copies use the application tree of h such sources and the same application tree of h such patterns. Reduce the copies independently in their original positions. This gives exactly h holes. We never extract a one-hole witness from an arbitrary repeated witness. In general that implication fails, as the [two-symbol example](../choice/README.md) shows.

## 2. Guard estimate at every stopping point

Fix any K. Assume just that **none of 0 through K is productive**. For each such input there is a finite bound on the number of pulses in any finite prefix, by negating productivity. Take their maximum b. Let L count leaves other than B, including variables. In particular L(H u) = 1 + L(u). Let F = b + K.

Write P^d v for d nested applications of P to an arbitrary v. A step in this term preserves at least d outer layers. For d = 0 there is nothing to show. For d + 1 the head P has just one argument, so the step is in that argument and the induction hypothesis applies.

A depth-d guard is any reduct of A (P^d v) N for some v. It stays a guard after a step by concatenation. We claim that **a depth-d guard g with L(g) ≤ K has d ≤ F**.

Before entering the program the guard has the form

    H^i (A (P^d v′) (Z^i N)).

This holds at the start. The i frame heads H are inert. A reduction inside the counter preserves the prefix. The stack Z^i N is irreducible. The only other possibilities are increment and entry. Increment produces exactly the next displayed form. Entry produces the initial machine configuration on i zeros, still under those same i frames. In the choosing case d ≤ L(g). In the running case i ≤ L(g) ≤ K because no step can remove an H in that outer string. Hence b bounds this input.

If d ≤ b the claim follows. Otherwise consider the part of the path after entry, ignoring the i inert frames. Use simultaneous induction on its length with the following three cases. A completed machine prefix has h pulses. Its stack words r and l are represented by nested Z and O with base N. Write r and l also for those trees.

1. At an instruction boundary we have Qq r l w for the correct configuration, with w = P^(d−h) v′. Each data constructor lacks its selection arguments. The proper function prefix Qq r l lacks its counter. They have no steps. A step in w preserves the required layers. Dispatch of swap, push or pad gives the next correct boundary with unchanged h. Dispatch of pop or pulse enters one of the next two cases.
2. At a pop the term is r (Qe N) Qf Qg l w. Besides steps in w, only the selection in the left prefix is possible. When r is empty it selects Qe N. At Z u or O u it gives Qf u or Qg u. The remaining l and w are still applied to that result. This is the correct next boundary with h unchanged.
3. At a pulse the machine has a next prefix with h + 1 pulses, so h + 1 ≤ b < d. The counter therefore has an outer P. The term is P u (Qj r l), with u protected to depth d − h − 1. The continuation Qj r l is irreducible. Steps inside u preserve its layers. The P contraction resumes the correct next boundary with h + 1 pulses.

The initial boundary has h = 0. These cases include paths ending between dispatch and a selection or payment. At each point at least d − b copies of P remain, counting the exposed P before its contraction. Hence d − b ≤ L(g) ≤ K. This proves the claim even for arbitrary v. For example, the forged pop in the paper can erase its counter, but the stack it needs cannot appear at a canonical boundary during this induction.

## 3. Induction on possible costs

Let M count B leaves. Write cost(x,k) for the least relation generated by the following clauses, with all costs natural numbers.

- A leaf costs one for B and zero otherwise.
- From cost(x,a) and cost(y,c) infer cost(x y,a+c).
- From cost(w,a) and cost(y,c) infer cost(E w y,k) when w is protected to depth d and a+c ≤ k+d.
- With the same inequality infer cost(D w y,k) when w is a guard of depth d.

Ignoring both optional discounts always gives cost(x,M(x)). We prove **if cost(x,k) and x → z, then cost(z,j) for some j ≤ k** by induction on the derivation of cost(x,k).

A leaf cannot step. If the last clause used is ordinary addition and the step is in a child, use induction there, keep the other cost and add. At a discounted node, a proper step is in w or y because E w and D w have no root step. Use induction on that argument. The prefix or guard property persists and the inequality still holds with the old k. At D there is no further case.

For a step at the root under ordinary addition, inspect the costs along the function spine. Every proper function prefix of the left side has fewer arguments than its head needs to fire. In particular it cannot be a discounted E with two arguments. Its head cannot be D either, since D has no rule. Thus the cost there was ordinary addition down to the head. Each actual argument has its own derivation and the head has cost zero. This rules out a contraction that removes only part of a discounted item by matching it as a proper function prefix.

For any head other than E, each right side contains no B and uses each formal parameter at most once. Check the pop in particular. It supplies three fixed state symbols but it uses r, l and w once each. The two bit rules discard two unchosen continuations. V discards its argument. So the old derivations for retained arguments and ordinary addition give cost at most k. There is no requirement that any argument have an intended data type.

At E the ordinary case starts with d = 0. In the discounted case use its given d. Write a,c for the argument costs, so a+c ≤ k+d.

- Push adds P to the counter and Cell and the atom to the stack. Only that atom can equal B. By ordinary addition the two new costs sum to at most a+c+1 ≤ k+(d+1). The new prefix has depth d+1.
- Join also adds one P. The other new symbol is Join. The new costs sum to a+c ≤ k+(d+1).
- Finish gives D (A w N) (y Top). The new costs sum to a+c, and A w N itself is a depth-d guard.

The appropriate discount gives cost k in each case. This completes preservation. Induction on path length now gives a cost at most M(X) for every reduct of any source X.

For the second induction suppose cost(x,k) and L(x) ≤ K. We claim

    M(x) ≤ k + F L(x).

The leaf case is immediate. Ordinary addition adds both inequalities, since each child has L ≤ K. At a discounted node, both arguments satisfy the hypothesis. The new head is one non-B leaf outside both arguments. Depth d is at most K by prefix length at E or at most F by the guard estimate at D. Therefore

    M(x) = M(w) + M(y)
         ≤ a+c + F (L(w)+L(y))
         ≤ k+d + F (L(w)+L(y))
         ≤ k + F (1+L(w)+L(y)).

This charges each discount to a different head even when discounted nodes nest.

Set K to the fixed non-B count of C. Any all-B target leaves L(C[t]) = K. If none of 0 through K is productive, the two inductions bound M(C[t]) by M(X) + F K. A tree with one more B than this bound, inserted in every hole, contradicts it. Thus **every successful pattern bounds a productive input**. There is no restriction on X.

## 4. An effective reduction with a fixed set of states

Use the unrelativized [arithmetical hierarchy](https://math.berkeley.edu/~marks/notes/computability_notes_v1.pdf#page=67). A computable many-one reduction maps each instance to a single new instance by a total algorithm, preserving both answers. Fix decidable relations R and S once so that the following sets are respectively Σ⁰₃-complete and Π⁰₂-complete.

    A₃ = { e | ∃i ∀j ∃s R(e,i,j,s) }
    A₂ = { e |    ∀j ∃s S(e,j,s) }

For existence one can take the third jump of the empty set for A₃ and the complement of its second jump for A₂. Their normal forms and completeness follow from [Post’s theorem](https://math.berkeley.edu/~marks/notes/computability_notes_v1.pdf#page=68), complementing the second normal form and encoding tuples of natural numbers by a single number. The deciders for the two matrices are fixed finite programs.

**Controller lemma.** There is one deterministic finite control, except for a single pad length k, whose input i is productive exactly under the following conditions.

- For k = 2e, the condition is ∀j ∃s R(e,i,j,s).
- For k = 2e+1, it is ∀j ∃s S(e,j,s), independent of i.

**Proof.** On a stack of i zeros, push a one and then pad with k zeros, in two distinct initial states. The active word read from the top is now 0^k 1 0^i. The other stack is empty. Neither header state is reachable from the subsequent controller.

Use a fixed deterministic tape algorithm on this word. Scan the first segment in pairs to obtain e in unary and the parity bit. Read the second segment up to blank as i, possibly zero. Use registers for e,i,j,s in delimited unary blocks. Start j and s at zero. Run the fixed decider for R on copies of these blocks on even parity, or S on copies omitting i on odd parity. On failure increment s and repeat. On success pass through a distinguished signal state once, increment j, reset s to zero and repeat.

All of this uses finite control over a finite tape alphabet. For clarity, a separate work track can carry the decider’s tape. Keep the registers and a permanent origin on other tracks. Mark the ends of the visited work interval, extending the marks whenever the simulated head crosses one. This allows clearing the finite interval on return from the decider. Scanning to delimiters, copying a unary block by marking each processed stroke, and shifting a finite suffix by one cell implement the register operations. Several tracks are single tape symbols from a finite product alphabet. The only unbounded storage is on the tape. Every call returns because both matrices are decidable.

To compile to the specified two binary stacks, choose a common positive block width sufficient to encode each tape symbol, including blank. Initially move the raw bits from the active stack to the other by popping, swapping, pushing and swapping back until empty. Then transfer them in reverse order, pushing the block for each input symbol onto the original stack with its last bit pushed first. The original first symbol is now the first complete block. The other stack is empty. All further stack operations preserve complete blocks at simulated instruction boundaries.

The active stack represents the current cell and its right tail. The other represents the left tape with the nearest cell first. Beyond either stack are blanks. Pop one block to read the current symbol, returning blank if the stack was empty. Hold the finite symbol and control state in finite control. For a right move, push the written block on the other stack. For a left move, push the written block back onto the active stack and transfer the nearest left block on top of it, using blank on empty. For a stationary move, restore the written block. Each operation on the other stack uses swaps to access it and restore orientation. Every block read has a finite decision tree of pop instructions. Each block write has a finite chain of pushes. Empty tests use the empty continuation of pop. No test looks inside a combinator argument.

This construction produces a finite list of states. Each instruction has a destination and a pop has three. An unconditional jump can be incorporated in the preceding destination or implemented by two swaps. Insert one pulse when simulating the distinguished signal state and none elsewhere. Use distinct state names for subroutines and the two header states. Each simulated transition completes in finite time. Thus reaching j successes takes finite time exactly when the first j searches succeed. A first failed search keeps incrementing s without ever producing another pulse. This proves the lemma.

**Encoding the output.** Number the resulting states once. Use the same 15 non-state symbols and these numbered state symbols for all k. Put the rule list of Section 2 in this fixed order, with one E push alternative per symbol. Use a length for each list and prefix trees with separate tags for application, symbol index and formal argument index. Encode naturals, for example, as that many ones followed by zero. Index the last formal argument by zero. The only variable row has left side Qpad r l w and body

    Qnext (Z^k r) l w.

Each Q with its index denotes a single symbol. To emit the subterm Z^k r, repeat the application tag and symbol code for Z exactly k times, then emit the parameter code for r. The table writer terminates for every k. Alphabet, arities, branching lists and all other rows are unchanged. Thus the map does not have to run any search to produce its output.

**Existence.** Send e to the table for 2e. Section 1 and the last paragraph of Section 3 prove both directions for each stated multiplicity, including at least two. If e lies outside A₃, no context can work even with free variables. If it lies in A₃, the positive pair is closed and has an application at its root.

**Supplied pair.** Send e to the table for 2e+1 together with E V U and D U □, copying both a fixed number of times for other multiplicities. This pair is computable without any witness. Membership in A₂ makes input zero productive. Nonmembership makes every input unproductive, so even this pair fails. We do not assert that the pair for input zero works only when zero is productive on arbitrary programs.

**Upper bounds.** Encode variables by natural indices and use an additional hole tag for a pattern. Reject malformed tables or invalid supplied pairs. Ignore strings that do not encode closed targets in the specified alphabet. A derivation certificate is a finite list of pairs consisting of a binary tree address and a rule index. For each step inspect the function prefix for the exact left side at that address, perform the indicated substitution and compare the final tree with the filled pattern. Invalid steps fail. These finite tests also cover an empty path and an empty signature. The resulting quantifiers are existential pair, universal target, existential certificate, or just the latter two for a supplied pair. By completeness and Post’s theorem the degrees are 0‴ and 0″, respectively.

**Pattern size.** If a total computable function of a table bounded the minimum size of a successful context whenever one exists, the same function would bound the least productive input on these positive tables, provided size dominates the fixed non-B leaf count. Denote the computed bound by f. For every b ask if some i ≤ f has some finite run with more than b pulses. This is Π⁰₂ because the input and run are finite existential data. A productive input in range gives a positive answer. Conversely, if none in range is productive, the maximum of their finitely many bounds refutes the test. This would put A₃ in Π⁰₂, contradicting [strictness](https://math.berkeley.edu/~marks/notes/computability_notes_v1.pdf#page=69). The size measure must dominate the fixed non-B leaf count. Counting only holes does not suffice.

## 5. Attribution and verification

[Statman’s original question](https://tlca.di.unito.it/opltlca/problem10.pdf) concerns the standard calculi. [Peng, Theorem 1.3, p. 2](https://hexagonmath.org/pdf/2612.01327v1#page=2) proves the two lambda answers by a recurrent closed β generator and the negative answer for weak SK with or without primitive I. The present table classification is a separate question. The [source notes](../sources/README.md) include the precise version and reading limits.

Lean proves the program-to-table implications and their local estimate. The arguments for effective coding, the fixed controller, the arithmetic hierarchy and pattern-size noncomputability in Section 4 are ordinary proofs.
