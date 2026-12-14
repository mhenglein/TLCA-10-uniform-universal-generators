# Agreement in the extensional lambda calculus

[Issue 108](https://github.com/mhenglein/TLCA-10-uniform-universal-generators/issues/108) · [Approach](../research/approaches/A108.md). Ordinary proof. Use open weak SKI with the usual left association and no rule for free names. Only Z has a choice. All statements about literal targets refer to finite forward paths in the original system.

**Theorem.** If the ordinary lambda interpretations of the finitely many closed SKI alternatives are all βη-convertible, there is no generator in a fixed positive pattern. No normalization hypothesis is needed. The result allows open sources and fixed siblings. It suffices to treat nullary choice, which includes applied choice.

The argument constructs one ordinary SKI projection. A finite proof witnesses how each branch relates to this projection. On an application the two children can have their own witnesses even when the function is already saturated. Only observations in the original syntax count as outputs. In particular we will not use an obstruction to generation in the lambda calculus, where there is none.

## 1. Finite witnesses

For this projection only, use the following optimized bracket, in the order displayed.

    ⟨x⟩x       = I
    ⟨x⟩T       = K T                   if x is absent
    ⟨x⟩(G x)   = G                     if x is absent from G
    ⟨x⟩(G H)   = S (⟨x⟩G) (⟨x⟩H)      otherwise.

It has the ordinary bracket substitution path by induction. Multiple brackets bind from the right. Write D ⇝ P for a finite witness built from these rules, in which D,P are ordinary terms in a finite list of formal parameters.

* If D reaches a variable v by head steps, take P = v.
* If D reaches G H by head steps, and G ⇝ L, H ⇝ N, take P = L N. The path may have length zero and G H can be a redex.
* If D x ⇝ U with a new formal variable x, take P = ⟨x⟩U.

Here head steps contract the shortest redex prefix at the tip with any further operands undisturbed. The rank is one plus the maximum rank of the children, with empty maximum zero. A witness records the indicated fixed paths. The parameters of P are a subset of those of D. If D is literally a variable applied to any list of variables, P is D itself. Indeed no head step is possible, application splits literally, and abstracting one newly appended variable cancels the last application. Both assertions follow by induction on the witness.

### Why βη-conversion supplies a common P

Interpret ordinary terms by replacing S,K,I by λabc.a c (b c), λab.a and λa.a, respectively. Write this translation as D*. In the other direction compile a pure lambda term U to ordinary SKI by applications, variables and the optimized brackets above. This compilation respects renaming of bound variables and gives literally identical terms across an η-contraction. Indeed ⟨x⟩(G x) = G if G omits x.

If D* →*β U, there is a witness D ⇝ compile(U). Induct on U.

* At λx.V use a fresh x. The interpretation of D x beta-reduces to V, up to the indicated renaming. Use the last rule.
* At an application or variable use [head factorization, Accattoli, Faggian and Guerrieri, Theorem 11](https://arxiv.org/pdf/1908.11289#page=13). First take the deterministic beta head steps, then nonhead steps. Since U is not an abstraction, the head segment never proceeds inside a leading binder. At an application the nonhead steps cannot contract the root, so reduce the two children separately. At a variable the head segment must already have reached that variable.
* To read the head segment back, group the beta steps for each ordinary head contraction. They consume three, two or one operand for S,K,I respectively. At a complete group boundary the whole term is literally the interpretation of the current SKI spine. If the segment stops partway through a group, the partially applied primitive has interpreted head an abstraction, with any remaining operands untouched. Thus at an application endpoint the last operand is still present as the last SKI operand at the preceding complete boundary. Split there. Its function part can take the same partial group of beta steps. In either case we have D reaching G H by ordinary head steps, with G* and H* beta-reducing to the respective children of U. Use induction on those children. A variable endpoint is necessarily a complete boundary and gives the first rule.

By [Church–Rosser for βη and η-postponement, Hindley and Seldin, Chapter 7](https://doi.org/10.1017/CBO9780511809835.008), in particular Theorems 7.13 and 7.15, each of the finitely many interpretations has a beta reduct reducing by η alone to one common lambda term. Compile those beta reducts. This gives one and the same P. Conversely each witness implies βη-conversion of its two interpretations by induction, using abstraction and extensionality for the last rule.

The rest of the proof uses only the finite witnesses for the alternatives and their common P.

## 2. Tracking a given head computation

Decorate application trees by allowing a record D ⇝ P′ with decorated terms supplied for its earlier formal parameters. The ordinary case uses only SKI and a fixed finite set of inert names outside the records. In the switch case allow Z too. Define the actual reading |E| and projection πE structurally at ordinary nodes. At a record use D on the actual readings and P′ on the projections. At Z use Z and the common P respectively. Formal variables are always renamed apart from the terms substituted. No substitution into a template is recursive.

Take any finite path to a prescribed actual term. Factor it into head steps and separate reductions in the arguments of the final spine as in [the proof of C106, §2](2026-12-14-gates-agreement.md). This is weak SKI factorization, allowing the designated choice at Z. In particular there is no requirement that the head run be taken as far as possible. We give instructions between decorated states for following its head segment.

Ordinary head steps work with the decorated operands and agree with projection. A requested choice of D replaces the tip Z by its record, with no change of projection. If the segment ends with Z at the tip, leave that Z alone. A plain primitive or inert tip at the end is likewise a structural stop.

At a record take the initial block of r consecutive abstraction rules, possibly empty. The next rule prescribes a head path

    D x₁ … xᵣ →* T,              T = v  or  T = G H.

Write U for v or L N, respectively, using the two child witnesses in the application case. Thus P′ = ⟨x₁,…,xᵣ⟩U. Take k equal to the lesser of r and the exterior operand count of the decorated record, save the first k operands as the new actual inputs, and leave the excess as an exterior suffix. At projection this gives the ordinary bracket path to

    P_k = ⟨x_{k+1},…,xᵣ⟩U

on the saved projections, with the exterior suffix. While an actual step remains and the prescribed segment has not finished, its next step is forced whenever the operands are present. Until a parameter is exposed the only such steps are ordinary primitive contractions. If a needed operand is absent the actual head is idle. In that case k < r and there is no exterior suffix.

### Completing the segment

With all r inputs present, a variable result exposes the corresponding saved input. An application result exposes the application of the two child records on the same environment. These moves agree with P_k literally. Keep the exterior suffix.

With k < r the missing names must have been untouched trailing operands throughout. The first step using one would have lacked that operand. In particular the result is an application G H with H literally xᵣ, and

    G = D′ x_{k+1} … x_{r−1},

where D′ mentions no missing name. By §1, N = xᵣ and L omits xᵣ. Thus P_k is exactly ⟨x_{k+1},…,x_{r−1}⟩L by the η clause. Use the new record for D′ given by the child witness for G with these r−k−1 abstractions placed before it. This agrees literally on both readings. In particular the rule works even when one branch already has its answer before any new argument is supplied.

The new witnesses in both cases have strictly smaller rank. For any given finite list of starting witnesses only a finite list of records is needed, up to renaming. There are only finitely many possible k and one fixed head segment per rule. Application children and the preceding suffix operation strictly decrease rank. This finiteness concerns the templates, not the supplied terms.

### Stopping before completion

Here the tip is primitive. Let F be the intermediate symbolic expression with the untouched missing operands stripped off. Thus there is a fixed remaining path

    F x_{k+1} … xᵣ →* T.

Expand just F on the saved decorated inputs. Together with the exterior suffix this exposes the actual primitive and its arguments for a structural split. We do **not** assert an ordinary forward path from P_k to that expansion. There are finitely many such F.

The instructions terminate along the given finite head segment. In a completion spending no actual step, the actual leftmost leaf comes either from an earlier parameter or from the raw template. It cannot come from any newly arrived input, since the only zero-step syntax just appends new operands. Assign weight zero to ordinary atoms and Z, use the weight of the function at application and at a record take its rank plus the weight of the saved term at the literal tip of D if that tip is an earlier parameter. Otherwise just take the rank. At a zero-step completion the head weight strictly decreases by the rank drop or the move to the old parameter. This argument permits arbitrarily many new records away from the head. Actual choices cost a step.

## 3. A restricted exit calculation

Take a finite set J of forbidden free names. A J-exit at bound b is a path of ordinary SKI steps to a term of size ≤ b, with **every contracted redex** omitting J. The rest of its context may use these names. Such a step cannot remove any occurrence of a forbidden name.

Two tools will be useful.

1. Across a fixed ordinary path on formal inputs, a bounded J-exit transfers from the start to the end with a uniform size bound, after arbitrary substitution. Commute the given exit past the instantiated path by disjoint development. On the exit side the number of disjoint rounds is bounded by the original fixed path length. Each round increases a size bound by at most a fixed function of it. On the other side residuals of J-free steps are J-free, since copies have operands reduced from the original operands. This follows by iterating the disjoint square with the restriction, as in [C099](../research/claims/C099.md). There is no bound on the length of the given exit.
2. If Uσ has a bounded (J ∪ {x})-exit, then (⟨x⟩U)σ has a bounded J-exit, where x is fresh for the images of σ and fixed by σ. To see this, distinguish the maximal x-free subtrees of the symbolic U. Every allowed step in Uσ stays within one such substituted piece. No x can disappear. Each piece therefore has a bounded exit avoiding J. The bracket treats each maximal x-free piece as a unit, including in the η clause. Reinsert the indicated exits into that fixed expression. The estimate depends on the template and the bound, and is uniform in σ. The same reasoning works through a finite block of brackets.

### Two inductions

We first use the ordinary case of §2, with no Z. At each rank n establish the following assertions for finite lists of witnesses of rank at most n. Allow any finite fixed alphabet of ordinary free names and rename bound variables apart as needed.

* **Ordinary exits.** If |E| reaches a given fixed t then πE has a uniformly bounded ordinary exit. Allow arbitrary nesting of records with decorated parameters.
* **Restricted exits.** For terms built structurally from ordinary syntax and records on **ordinary**, undecorated parameters, a bounded J-exit of the actual reading gives a bounded J-exit of the projection. Parameters here may contain members of J. Uniformity is in the term and parameter assignments, for a fixed bound, list and finite alphabet.

At rank zero there are no records. At positive n take the first statement by induction on the size of the fixed t, using both assertions at smaller ranks. Close the finite list under the operations of §2. At a structural stop the head and operand count are fixed by t. Use tree induction on each operand. At a premature stop the actual primitive and count are likewise fixed. In particular there are boundedly many exterior operands. Expand F and use tree induction on these arguments. On the projected inputs σ this gives a bounded exit of Fσ, using only operand reductions, and bounded exits for the exterior operands.

Now append the missing variables J = {x_{k+1},…,xᵣ} freshly. The exit to the bounded result with those names appended avoids J. Commute it by tool 1 along the remaining path to Tσ. In the variable case Uσ = Tσ. In the application case apply **restricted exits at smaller rank** to the application of the two child records on ordinary parameters σ and the unfilled names. This gives a bounded J-exit for Uσ. The entire application may have reduced across its root. No separate exits of its two operands were assumed. Tool 2 now gives the required ordinary exit of P_k on the saved projections. Restore the exterior operands using their exits. At every preceding completed instruction the projections were related by forward paths. This proves ordinary exits at n.

For restricted exits at n, induct on the bound b for the exit size. A J-free actual tree is covered by ordinary exits at n, maximizing over the finite possible endpoints. Indeed the projection has no new free names and the ordinary paths from it cannot introduce them. At an application mentioning J, its root cannot contract along the given exit. Apply induction to its two children, each with a J-exit of size strictly below b because the final application node persists. Thus the uniform bound is independent of the size of the initial tree. Leaves need no work. At an individual record with ordinary substitution σ consider its first witness rule.

* In the variable case transfer by tool 1.
* In the application case transfer to the displayed G H on σ, then apply restricted exits at smaller rank to the application of the two child records. Here too the fact that G H could have lost every forbidden name matters.
* In the abstraction case append one fresh x. The old exit with x appended avoids J ∪ {x}. Apply restricted exits at smaller rank to the child, then tool 2 to remove x.

This proves the two statements in the indicated order. In particular the structural induction in the second assertion never has to enter a substituted decoration inside another record.

### Allowing the switch

With Z present repeat the proof of ordinary exits by induction on the size of the fixed t. A chosen Z uses a record from the given fixed list. An unchosen Z at a structural stop has its fixed projection P. For every premature stop the projected parameters are ordinary terms with no Z, so the already proved restricted assertion applies to the child records. Thus **every decoration in the switch case has bounded projected exit at each fixed actual endpoint**, including endpoints containing unchosen copies of Z.

## 4. Literal heads at the marker

If |E| reaches K or Kⁿ I, πE reaches that very literal ordinary term. For this assertion allow arbitrary finite witnesses. Induct on the size of the requested literal term. Follow the factored actual head path by §2. At a structural stop on the required atom there is nothing to do. For a K with one operand use induction on it. An unchosen Z cannot supply the requested head.

At a premature stop the actual spine is idle, although a prescribed step is left. Hence k < r and no exterior suffix remains. We give one extra detail about the projection of a prescribed segment. If it reaches a variable applied to a list of variables at any point, the segment must end there, and U is that same expression. This follows by §1 on its children, or by the variable rule itself.

* At I the prescribed step on the missing list yields x_{k+1} … xᵣ. Therefore P_k is I by η cancellations followed by the identity bracket.
* At a bare K there must be at least two missing names. The step yields x_{k+1} followed by x_{k+3} through xᵣ. After cancelling those trailing arguments, ⟨x,y⟩x = K gives the required result.
* At K G the prescribed step drops x_{k+1}. Thus U omits that name and P_k = K P_{k+1}. The remaining segment and the same child witnesses, with abstractions for the still missing inputs, give G ⇝ P_{k+1}. Unused parameters can be removed by renaming the witness data, or given a dummy I. The actual G on the saved terms reaches the shorter chain by the operand path. Apply induction to the record for G. Prepend the literal K.

This argument does not require the shorter record to be in the list used for the fixed-exit estimate.

## 5. Bounded sources and contradiction

Recall [C067](../research/claims/C067.md). A uniform ordinary source bound and finite exits give a common source bound for all the prefixes and individual arguments of an application. A fixed expression on bounded sources has bounded source, and forward reduction preserves a source bound.

As in [C106, §5](2026-12-14-gates-agreement.md), request K I (Kⁿ I) in a fixed context. Retain one copy and contract the others to I. When following the hole, keep source bounds on the projected term and the projection of every saved input of every record within it. These hold initially. At each instruction boundary of §2 the projection reduces from the entering projection. The actual term still reaches the requested subcontext, hence also the fixed result with I in place of the marker. By §3 its projection has bounded exit. Use C067 at **all** these boundaries with the same entering bound. Each newly saved input was a spine argument there. All previously saved inputs are merely carried or copied, including in the application and missing-suffix cases. Thus none of these bounds has to be increased once per head instruction.

Split at the terminal application. At a structural stop the projection of its function and that of its operand have bounded sources by C067. At a premature stop the exposed F is from a fixed finite list with bounded saved inputs. Any exterior suffix has bounded length, since the actual terminal spine is prescribed by the remaining context and the marker with two operands. Each suffix operand has a bounded source at entry to the instruction. Assemble the two child projections by application. The obsolete projected term need never reduce to them.

Spend one such estimate per edge of the fixed context and one final split at the marker. The right child then projects to a term of uniformly bounded source reaching Kⁿ I literally, by §4. This is impossible by the finite source pool and ordinary confluence, since these normal forms are distinct. This proves the theorem.

## 6. Why allowing the function its own witness matters

The earlier attempt in [A108](../research/approaches/A108.md) asked at each node for a common literal head and argument count after some common fresh extension, followed by recursive tests on the raw operands only. Call this test R. It fails transitivity, even on closed terms. Here is a counterexample independently found by two readers. Set

    J = S K K        F = S (K (S J)) K       D = S I I       G = S F J
    A = D D          B = D G                 E = G G.

On x the programs D,G reach heads x with respective arguments I x and K x (J x), each reducing to x. Thus D R G, and A R B by the saturated S at the start. Also B R E since B reaches G (I G) by head steps and I G reduces to G. The lambda interpretations of D and G both beta-reduce to λx.x x.

On A all the head states have S with three operands starting I,I or I with two operands. Indeed D X reaches (I X) (I X), and for X obtained from D by prefixing a succession of I applications, the left copy returns to D. For E put Y₀ = G and Y_{i+1} = K Y_i (J Y_i). With Y = Y_i and Y′ = Y_{i+1} the complete cycle is

    G Y → F Y (J Y) → K (S J) Y (K Y) (J Y) → S J (K Y) (J Y)
        → J (J Y) Y′ → K (J Y) (K (J Y)) Y′ → J Y Y′
        → K Y (K Y) Y′ → Y Y′ →* G Y′.

There is no I on this side. The only S states with three operands start with F,J or J,K Y. The other S states have four operands. A common fresh suffix is untouched in both runs. A match would require I R F or I R K Y. The latter two programs contain no I. On a nonempty list I can expose the first variable. F can only expose the second, and K Y discards the first. Thus neither match works. Nevertheless the two separate application children of D D and G G have common projections by §1. The theorem covers these divergent programs.
