# Agreement on one list of fresh inputs

[Issue 106](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/106). Ordinary proof. We use weak SKI throughout, with applications associating to the left. Only Z has a choice, among a nonempty finite list of closed ordinary D. All ordinary work permits free variables. Square brackets with bound variables denote unoptimized SKI abstraction.

## 1. Changing a branch by conversion

For a fixed source X the existence of a working positive pattern is unchanged by replacing any D by an ordinarily convertible D′. This holds for both immediate and applied choice, and each prescribed positive multiplicity. The pattern may change.

It suffices by ordinary confluence to take one ordinary contraction D → D′. Every new path can be simulated with the old program, taking this step at each insertion. In the other direction keep a path in the new system from X to the old result modified by **one disjoint round** of ordinary contractions on pure subtrees. Initially the round is empty. An ordinary step commutes with the round by the disjoint square. On the modified side take the residuals of that step. A contraction inside a pure mark can be carried through it by the same square, leaving a single updated mark or none. If the old step is outside, it copies, drops or carries marks in its operands. An ordinary mark cannot be on the head of a proper partial prefix since that prefix has too few operands. Every surviving marked redex is still pure. A choice introduces a new disjoint mark at the contracted redex inside the inserted D exactly when it is the changed branch. No old mark can contain Z. In the applied case the preexisting marks on the operand stay disjoint from this new one. This proves the simulation by induction, including distinct choices on copies made by S.

Request the old target with every leaf c encoded by K c Z, as in [C040](../research/claims/C040.md). Its pure subtrees are normal. Every ancestor of the encoded target contains Z. Thus every copy survives the round literally. Only fixed siblings can change, each in finitely many ways. All these images of each original sibling admit one ordinary common reduct, treating Z as inert, by ordinary confluence. Use that fixed sibling in the new pattern. Decode all tags. This proves the assertion, preserving closedness when required. This argument alone does not transport a prescribed pattern.

## 2. The stronger obstruction

Suppose that for some r ≥ 0 and distinct fresh variables,

    D x₁ … xᵣ →* T

for every branch D with the **same** ordinary T. There is no generator in a fixed positive pattern. No normal form of T, no idle head and no agreement on shorter lists is assumed.

Use immediate choice, which includes applied paths. For r = 0 the previous result and [the ordinary obstruction](../research/claims/C004.md) suffice. Equivalently replace Z everywhere by T and request the ordinary markers K I (Kⁿ I), using the ordinary factor bound. We give a direct argument also allowing r = 0 below.

### Ordinary stages

Choose the least a between 0 and r for which

    T = Tₐ x_{a+1} … xᵣ

literally, with Tₐ using only the first a variables. For k ≥ a write Tₖ for the corresponding prefix. At stage k an **available piece** is a maximal subtree occurrence of T using only the first k variables. Distinguish occurrences, even if their trees agree.

Construct ordinary expressions Pₖ in the first k variables, backwards. Require Pₖ z →* Pₖ₊₁ with z replacing xₖ₊₁. Each Pₖ must be a fixed expression on the available pieces, treating their occurrences as independent slots.

* For k ≥ a put Pₖ = Tₖ. The prefix is one available piece.
* For k < a, if T = xₖ₊₁ … xᵣ, put Pₖ = I. If k+2 ≤ r and T is xₖ₊₁ followed by xₖ₊₃ through xᵣ, put Pₖ = K. In the latter case a = k+2 and the next stage is K xₖ₊₁ by the following clause.
* If k < a and xₖ₊₁ does not occur in T, put Pₖ = K Pₖ₊₁. There is no dependence on the unused variable.
* Otherwise assemble each next piece by application from present pieces and the new variable z. Insert these expressions into the next stage. Abstract z **before** filling the present piece slots. This preserves those slots literally as units and gives the required transition by bracket substitution.

Apply the exceptional clauses only before a. Write P = P₀. All stage paths specialize to arbitrary actual inputs. In particular if an implementation already has a prescribed answer using only k of the r arguments and leaving the rest as literal trailing names in T, P on those k inputs can deliver Tₖ.

### Actual paths and finite records

Any path to a specified endpoint factors into head steps followed by separate reductions of the operands of the final spine. Here a head step contracts the shortest redex prefix at the tip, including a nullary choice of Z. For completeness induct on path length and factor the tail after its first step. Run the factored head segment from the original source with the first redex marked together with its chosen result. Contracting the disjoint marks reads the other run. Before each matched step, and at the end, fire marks on the head, deleting each such mark. Before a pair there can be only finitely many such deletions. All remaining marks lie in arguments. Perform the paired step with the same choice when needed and carry, erase or copy the marks. The remaining marked steps and the factored operand steps are now all inside operands. This proves factorization without bounding the length of the rearranged path by the old length.

For each given ordinary path from D with r symbolic operands to T fix one such factorization. Its head segment ends at a spine

    b W₁ … Wₗ                  T = b U₁ … Uₗ,     Wᵢ →* Uᵢ.

For each operand path choose a head factorization in turn, recursively down the strict subtrees of T. This gives finitely many records (W,U) with a specified head segment and child records. They are ordinary open paths on the original variables. No head normalization is required.

Decorate actual expressions by permitting a record with a list of already given decorated inputs E₁,…,Eₖ, when its raw W uses only these inputs. Its concrete reading is W with their concrete readings substituted. Its projection is U with their projections substituted. All records used this way are fully supplied in the sense that W needs no other name. The list may include unused inputs. Elsewhere use ordinary application, ordinary leaves and Z. The concrete reading of Z is Z, its projection is P. Call the two readings |E| and πE. The initial source has no records.

Follow a finite actual head segment with a list of trailing decorated operands. At ordinary K,S,I do the same on both sides, carrying entire decorated operands. At an unchosen Z where the segment ends, stop structurally. When a branch D is chosen, take k equal to the smaller of r and the actual argument count. Save these k inputs and leave any excess as the trailing suffix. Follow the fixed symbolic head segment for D with the first k inputs substituted. For a record use its saved inputs and follow its own specified head segment without consuming any exterior argument. The following conventions describe exactly when these instructions apply.

1. As long as a prescribed primitive step can be taken and the actual segment continues, the actual head step must be this one. Before any variable is exposed no step inside a substituted input is required. If a prescribed step needs an absent argument, the actual spine is idle. There is then no exterior suffix since fewer than r inputs were present.
2. If the prescribed segment completes, expose the resulting atom b or the indicated Eᵢ at a variable. Use its raw operand records on the same saved list as new arguments. A trailing suffix stays unchanged. At k < r all missing variables have been untouched trailing operands throughout, since touching the first one would have required a step unsupported by the actual list. Their individual reductions in T are identities. Thus T = Tₖ xₖ₊₁ … xᵣ, a ≤ k and the preceding operand records use only the k given names. Projecting this transition is an ordinary path through Pₖ at a choice or equality at a record. This includes a zero-step prescribed segment, even at a primitive head.
3. If the actual segment stops before the prescribed one completes, the actual head is primitive. Write the current expression as F on the saved inputs followed by the untouched exterior suffix. Here F is the raw intermediate expression with the missing trailing names stripped off. In the choice case F xₖ₊₁ … xᵣ →* T, and for a record F →* U. In both cases F has primitive head. We may now expose the actual primitive and its arguments by expanding **this one** F on the saved inputs. This gives a structural root for splitting. No assertion that the old projected term reaches this expansion is made.

Completing records uses no induction through a computation of unknown length. Between actual steps, exposing a variable without a step goes into one saved input. For example give a decorated term height zero at ordinary atoms and Z, the height of its function at application and one plus the maximum of the saved input heights at a record (maximum zero for an empty list). Each such move decreases this height at the head. An exposed primitive either stops or takes a step. An actual choice costs a step. This proves termination of the instructions on the given finite segment.

## 3. Fixed exits

For fixed t there is a finite set of ordinary exits for πE whenever |E| →* t, uniformly over the decorations just defined. Induct on the size of t and use head factorization and the instructions above. At a structural stop reduce the projections of the operands to their finite exits by induction. The head has a fixed image and the arity is fixed by t. Include the case of a lone atom.

At a stop before completion, take F on the projected inputs. Its head primitive is unchanged. Its operands and the exterior suffix are projections of decorated expressions whose concrete readings reduce separately to the proper corresponding subtrees of t. Induction thus gives an ordinary reduction

    F[πE₁,…,πEₖ] →* e

with e in a fixed finite set, and fixed finite exits for the suffix. The arity excludes any unbounded exterior suffix. For a record, commute the fixed path F →* U past this reduction by disjoint development. The result on the e side takes at most the original number of ordinary steps of the fixed path in **disjoint rounds**, each of finite branching. Thus the projection U[πE₁,…,πEₖ] has a finite set of exits.

For a choice with missing variables, append these variables without substitution. Commute the fixed path F xₖ₊₁ … xᵣ →* T against the path to e xₖ₊₁ … xᵣ. On the latter endpoint the same fixed bound on disjoint rounds applies. On the T side only steps avoiding future names are needed. Indeed in the commuting square a redex avoiding those names has residuals whose operands are reducts of its old operands, hence still avoid those names. This is the hereditary restriction in [Peng's development lemma](https://github.com/Galuisss/double-fixed-points-and-uniform-universal-generators/blob/075d307f1acc50eb6585c66221867a56ddab7cd6/WeakCL/Development.lean). Iterate Dev.diamond across the two finite paths, keeping each disjoint round and its own restriction. Choose future names outside the fixed exit lists and the given decoration. Equivalently rename them apart first. The projected inputs omit them, and so do the extracted piece exits.

Every such step stays within an available piece of T on the projected inputs. Any passage across its boundary would contract a redex containing a future variable, and none of those variables is lost. Hence each available piece reduces to a subtree of one of finitely many results. P on k inputs reaches Pₖ, a fixed expression on these pieces. Give their copies the indicated finite exits. The same argument applies when no variables are missing, with T one piece. There are only finitely many choices of F and k. This proves the assertion including premature stops.

## 4. Literal chains

If |E| reaches K or Kⁿ I, the projection reaches the very same term. This is a separate assertion from the fixed-exit bound. We may enlarge the record set for this assertion alone, permitting an initial expression F at stage k with F xₖ₊₁ … xᵣ →* T, projected as Pₖ on the saved k inputs. Use a prescribed head factorization of this path, with the same conventions for the subsequent records. Here the initial expression is used alone, with no trailing operands. The same completion argument applies if that segment completes, and any fully supplied records it introduces use strict subtrees of T.

Prove the assertion by induction on the size of the requested literal term. Follow the head part of a factored path with the terminating instructions of §2. A structural stop on K or I preserves that atom. At a structural K with one operand apply induction to the operand. An unchosen Z cannot be the required head.

A stop before completion at a fully supplied record, or with all r inputs supplied, is impossible because the required head is idle even with any actual suffix present, whereas a prescribed internal step remains. In the remaining case k < r and there is no suffix. The symbolic primitive and argument count already agree with the literal target.

* At I the next prescribed contraction takes the next variable. From there only a variable followed by trailing fresh names is possible. Hence T = xₖ₊₁ … xᵣ and Pₖ = I.
* At K alone the next prescribed contraction requires two more names, giving exactly xₖ₊₁ followed by xₖ₊₃ through xᵣ. Thus Pₖ = K.
* At K G the next prescribed contraction drops xₖ₊₁. T omits that name, so a > k and Pₖ = K Pₖ₊₁. Use G as the new initial expression at stage k+1 with an unused dummy I at position k+1. The rest of the prescribed factorization applies after the indicated contraction. The concrete G on its saved inputs already reaches the shorter chain by the terminal operand reduction. Induction gives that literal chain from the next projected stage. Prepend K.

These cases include n = 0. The induction does not measure any of the lengths of the later operand reductions.

## 5. Bounding the cost at a split

Use [the ordinary simultaneous bound](../research/claims/C067.md). From a common ordinary source bound and a fixed finite set of exits it gives a common source bound on every spine argument and prefix. Sources remain bounded on forward paths, and a fixed expression on bounded sources again has bounded source.

Request Nₙ = K I (Kⁿ I) in a fixed one-hole context. Collapse other copies to I if necessary. At a given remaining subcontext assume uniform source bounds on πE and on the projections of every saved input of every record in E. The initial undecorated source satisfies this. Follow the instructions for the head segment to the next split, stopping before expanding an unfinished F. Every decorated intermediate **between** instructions still reaches the requested subcontext on the concrete side. Hence it reaches the corresponding fixed subcontext with I substituted for Nₙ. Its projection has a fixed finite set of exits by §3. These intermediate projections are ordinary reducts of the entering projection, so the same source bound suffices. Apply the simultaneous bound uniformly at all these states.

On a choice, all newly saved inputs are spine arguments with this uniform bound. When a fully supplied record completes, its child records inherit the same saved list, with the same bound. Ordinary steps only carry, copy or erase existing records. Thus the estimate is independent of the number of head instructions, including when a record is used as an operand of a later choice. Specifically a new list is bounded from the common entering source and exits at the choice itself. It need never be estimated by applying a successively larger bound to the previous list.

At a structural application stop, take the prefix omitting the last operand and that last operand. Their projections have bounded sources. The remaining possibility is the stop before completion. The exposed F ranges through a finite list, with its own saved input projections already bounded. The untouched suffix has bounded length since the remaining context is fixed and the marker itself has exactly two operands, and its individual projections were bounded at entry to this instruction. Form the structural application from these ingredients as in §2. Both child projections now have bounded sources and all record inputs retain the previous bounds. The stop on an atom would not allow a split.

Follow the path of the context, spending one such estimate per edge. The bound can be maximized over the finitely many collapsed shapes. At the marker do one final split, with fixed exit I for the collapsed marker and fixed actual spine length two. Its right child reaches Kⁿ I. By §4 so does its projection, of uniformly bounded source. There are only finitely many ordinary conversion classes at bounded source and the normal forms Kⁿ I are pairwise distinct. This proves the obstruction.
