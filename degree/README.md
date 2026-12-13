# The degree of uniform generation

**Theorem.** For finite combinator systems with competing rules, existence of a uniform generator is Σ⁰₃-complete under computable many-one reductions. This holds for **one hole**, for **any positive number** of identical holes, and for **each prescribed positive count**. All three have Turing degree 0‴. Checking a supplied source and pattern is Π⁰₂-complete, of degree 0″.

A many-one reduction is a single computable transformation that preserves yes and no answers. Each completeness statement gives an upper bound and a matching reduction from every problem at that level. In particular, no search for finite, effectively checkable certificates can recognize all and only the positive systems.

Hardness holds on a fixed finite alphabet with fixed arities from 1 to 4. No rule duplicates an argument. Only a string of nested zero constructors in one deterministic rule body varies. Both rows that offer choices are fixed.

**Idea.** A printer can build any tree, but each operation leaves a token beside the output. A machine can remove these tokens. Choosing its input i leaves i permanent symbols. A fixed pattern bounds this visible record on targets made of just one special atom. Even an arbitrary source cannot escape that bound.

**Problem.** Trees consist of symbols, optional free variables and binary application, written left associatively. Each symbol F has one arity k and a finite list of bodies, possibly empty. At any position replace F x₁ … xₖ by any listed body with the actual trees substituted for its distinct formal parameters. Bodies use only parameters, symbols and application. Each choice is local. Write →* for a finite sequence, possibly empty.

Find a source X and a pattern C with the required number of holes such that X →* C[t] for **every closed tree** t. Every hole receives the same literal t, even if reducible. We allow variables in X and the fixed parts of C. Requiring closed witnesses and a proper application pattern preserves the degrees. Our positive witnesses satisfy both restrictions and our impossibility proof allows all witnesses.

**Upper bound.** Code lists by length and trees in prefix order with distinct tags. Validate the table and the witness, then test

    ∃ (X,C)   ∀ t   ∃ d   [d records X →* C[t]].

A certificate d lists addresses and rule numbers. Execute it and compare trees. This test is decidable. Ignore invalid target codes and reject invalid inputs. A supplied pair removes the first quantifier. These are the defining Σ⁰₃ and Π⁰₂ forms.

[Statman’s question](https://tlca.di.unito.it/opltlca/problem10.pdf) inspired this variant. [Peng, Theorem 1.3](https://hexagonmath.org/pdf/2612.01327v1#page=2) settled the original weak SK and SKI and lambda questions. We study variable rule tables. The reduction below uses no obstruction for SK or SKI.

[Finite systems and holes](../weak/Choice.lean#L8-L50)  ·  [Main equivalences](../weak/RowResult.lean#L41-L96)

---

## 2. A printer with a visible input

A deterministic program has finite control and two binary stacks. It starts in state s with i zeros on the active stack and the other empty. The program runs indefinitely. A silent loop can replace a halt. Each instruction specifies the next state, branching on empty, 0 or 1 for a pop. A pulse leaves both stacks unchanged. Call i productive if finite runs from i have unbounded pulse counts. We prove that the table below admits a generator exactly when some i is productive.

Use inert symbols B, D, H, U with empty rule lists and arity one. All other arities are given by the left sides. The printer E can push **any** symbol a of the table, including itself and all helpers. Here are its rules and the stack operations. Vertical bars separate alternatives. Dots separate rules. Each Qq denotes one symbol with index q.

    E w y → E (P w) (Cell a y)  |  E (P w) (y Join)  |  D (A w N) (y Top)

    Cell x y f → f x y    ·    Join a y → y (Take a)    ·    Take a b y → Cell (b a) y

    Top x y → x    ·    A w r → H (A w (Z r))  |  Qₛ r N w

The machine stack constructors are N, Z and O for empty, zero and one. The token constructors are P and V. Write Lb = Z for bit 0 and O for bit 1. The remaining helper rules are

    N e f g → e    ·    Z r e f g → f r    ·    O r e f g → g r    ·    P w f → f w    ·    V f → U.

For Qq r l w use the body for its instruction, with destination j or destinations e, f, g. Here Z^k r means k nested zero constructors, written out in full.

    swap ↦ Qj l r w    ·    push b ↦ Qj (Lb r) l w    ·    pad k ↦ Qj (Z^k r) l w

    pop ↦ r (Qe N) Qf Qg l w    ·    pulse ↦ w (Qj r l)

**Example.** Start at E V U. Push B, push E, then join. Two cell pops give Cell (B E) U, with counter P (P (P V)). Finish and choose i = 2 by taking the first A rule twice. This gives D (H (H (Qₛ (Z (Z N)) N (P (P (P V)))))) (B E) after selecting the state and extracting the top. Four pulses suffice to reach D (H (H U)) (B E). The last pulse applies V.

**Why the input must remain visible.** A program can repeatedly pop a zero and pulse, then keep popping on empty without a pulse. Its input i provides exactly i pulses. If A could increment without leaving H, that program could pay for any requested tree by picking a new input each time. Here the resulting context would depend on the tree.

[Instructions and steps](../weak/Row.lean)  ·  [Complete finite table and correspondence](../weak/RowTable.lean)  ·  [Printer](../weak/RowPrint.lean)

---

## 3. Why arbitrary sources cannot cheat

**Sufficiency.** By induction on t, the printer can put t on any stack. Push an atom directly. For a b, build a, then b, then join. Leave t untouched throughout, even when it is a saturated printer. Each join uses Cell, Join, Cell, Take in order. Finishing exposes the top via Cell and Top. Finish after m operations and choose a productive i. Machine steps act on canonical stacks as displayed. Each of the first m pulses removes one P and the next returns U. Thus E V U reaches D (H^i U) t. Apply any positive number of copies of the source to one another and reduce them independently to obtain that many holes.

**Necessity.** Suppose no input is productive. Count B leaves by M and all other leaves, including variables, by L. In the binary tree H x adds one leaf. Fix K. Let b bound the pulses on all inputs i ≤ K, a finite maximum. Write F = b + K.

Call w protected to depth d if w = P^d v for arbitrary v. Internal steps preserve this prefix because P needs two arguments. A guard of depth d is a reduct of A w N for such a w. While choosing, each increment leaves one inert H and adds a zero. Thus an observed guard with L ≤ K is still choosing or has started with input i ≤ K. In either case d ≤ F. The guard is the first argument of inert D, never a function applied to the output.

To see the last assertion, while choosing all d tokens remain. After starting, if d > b, at least d − b tokens remain even partway through instructions. Canonical stacks have no steps. A pop exposes just the indicated stack selection before resuming. A pulse exposes P u (Qj r l), which can only resume with u or reduce inside u. Each exposed pulse counts against b, so it always finds a protected P. All other instructions jump directly. Reductions in the arbitrary tail cannot change those facts. Hence L ≥ d − b. More explicitly, after h completed pulses the active counter retains d − h protected layers. At the intermediate pulse step one of them is exposed as P u applied to the next state continuation. It disappears only when this redex contracts. Neither the state continuation nor the canonical stack data contain any redex. This accounts for a path stopped at any instant.

**Cost.** Give B cost one, other leaves zero, and add at applications. Allow a discount at E w y if w is protected to depth d, or at D w y if w is a guard of depth d. If w and y have costs a and c, allow any nonnegative cost k with a + c ≤ k + d there. This defines possible costs inductively. Initially M is always possible by ignoring all discounts. A term can have several possible costs. We need only one cost derivation at each stage, and we never assume the starting term came from the printer.

For example, a forged stack could erase a whole counter. We apply the pulse estimate only inside a guard started on the empty stack by A. Arbitrary helpers elsewhere will be controlled solely by their use of arguments.

[Partial executions](../weak/RowStage.lean)  ·  [Guards](../weak/RowGuard.lean)  ·  [Cost rules](../weak/RowCost.lean#L18-L56)

---

## 4. Preservation and completeness

**After any step some cost no larger is possible.** Induct on the cost derivation. Child steps use induction. Protection and the guard property persist. At a root rule, proper function prefixes of its left side are too short for any discount. So each actual argument has its own cost, with only a possible outer E discount. Every rule except E uses each argument at most once and adds no B. This covers forged machine states and erasure. On E, start at depth zero if needed. A push or join adds at most one B and increases the depth by one. Finishing converts protection to a guard of the same depth. An enclosing contraction can carry or discard a discounted subtree as an argument. It cannot split it as a proper function prefix.

For L ≤ K any possible cost k gives M ≤ k + F L. Induct on costs. Ordinary sums add. At each discount the head E or D contributes its own non-B leaf and d ≤ F, by protection or the guard bound. Consequently any reduct y of X with L(y) ≤ K has

    M(y) ≤ M(X) + F K.

Fill every hole with the same tree made solely of B. Take K to be the fixed non-B count of the pattern. Its filled B count can exceed the bound, a contradiction.

**Hardness.** Take a Σ⁰₃-complete predicate ∃i ∀j ∃s R(e,i,j,s) with decidable R. A fixed controller on i zeros pushes 1, then pads e zeros. It now reads e and i separated by a one. The two header states are never revisited. For j = 0,1,… search s in order, pulse once on success and advance j. Thus i is productive exactly when its row holds.

Two stacks implement this algorithm. Move the input to the spare stack, then back in fixed-width tape-symbol blocks. Keep the current cell and right tail on the active stack, reversed left tape on the other. Pop to read, taking blank on underflow. Moving right pushes the written block left. Moving left pushes it right and transfers one left block above it. Swaps access either side. Finite control handles blocks. Read one whole block at a time and push bits in reverse reading order. The spare stack starts empty, so underflow at a block boundary represents blank. Insert a pulse at each success and none in the simulation itself. Only the pad length depends on e. Writing out this rule is computable.

For a Π⁰₂-complete predicate ∀j ∃s S(e,j,s), ignore i. Either every row works or none does. To use a single fixed control for both reductions, put 2e or 2e + 1 in the pad instruction. Use parity to select which search to run. Supply the pair on page 3 at i = 0, copying if needed. This proves both lower bounds. [Post’s theorem](https://math.berkeley.edu/~marks/notes/computability_notes_v1.pdf#page=68) gives the degrees. Lean checks the program-to-table equivalences and the one varying row. The coding, controller construction and hierarchy arguments here are ordinary proofs.

[Cost proof](../weak/RowCost.lean#L80-L220)  ·  [Fixed rows](../weak/RowFixed.lean)  ·  [Controls](../weak/RowChecks.lean)  ·  [Two stacks](https://courses.cs.cornell.edu/cs4820/2025fa/handouts/turingm.pdf#page=12)
