import TerminalResult

/-!
A finite certificate at a literal tree identifies at most one row,
even if the witnesses use different programs. A successful pattern
must supply such a tree without using the size of the source.
-/
namespace Terminal
open WeakCL T Presentation.Choice Four
open Output (Code Realizes)
open Presentation (Term Pattern)

/-- Neither the input machine nor a predicate on rows is a parameter.
    The paths certify only a finite observation, never productivity. -/
def Reads (t : T) (j : Nat) :=
  ∃ p s bs, OneInput p s t ∧ Conv (stateWord p s) (checked j bs)

theorem Reads.unique {t : T} {i j : Nat} (a : Reads t i) (b : Reads t j) : i = j := by
  obtain ⟨_,_,_,u,h⟩ := a
  obtain ⟨_,_,_,v,k⟩ := b
  exact (checked_unique (h.symm.trans ((u.compare v).trans k))).1

/-- The list of tests is independent of the source and the input M. -/
def InPattern (q : Pattern 4) (j : Nat) :=
  ∃ u, Inside u (atK q) ∧ (Reads u j ∨ Reads (u ⬝ I) j)

/-- Both switches have the same necessary test on each supplied witness. -/
theorem required {p : Plan} {x : Term 4} {q : Pattern 4} (u : 0 < holes q)
    (w : Once.Produces (Unary.system (program p)) x q ∨
         Once.Produces (gate (program p)) x q) : ¬ LocalBound p (atK q) := by
  apply not_local (simulation p) u
  rcases w with d | d
  · exact fun t c => (d t c).map id (fun e => Unary.refines e)
  · exact d

/-- A subtree of the collapsed pattern must have an ordinary partial S reduct.
    This test needs no machine specification. -/
theorem partial_in_pattern {p : Plan} {x : Term 4} {q : Pattern 4} (u : 0 < holes q)
    (w : Once.Produces (Unary.system (program p)) x q ∨
         Once.Produces (gate (program p)) x q) :
    ∃ t, Inside t (atK q) ∧ ∃ l r, Red t (S ⬝ l ⬝ r) := by
  apply Classical.byContradiction
  intro none
  exact required u w fun t i => ⟨0,fun _ h => (none ⟨t,i,h.partialS⟩).elim⟩

private theorem inside_s_back {x y : T} (e : WeakCL.Step true x y)
    (h : Inside S y) : Inside S x := by
  induction e with
  | k => exact .left (.right h)
  | s => exact .left (.left (.left .here))
  | i => exact .right h
  | left _ ih =>
    cases h with
    | left i => exact .left (ih i)
    | right i => exact .right i
  | right _ ih =>
    cases h with
    | left i => exact .left i
    | right i => exact .right (ih i)

/-- Even with an unrestricted source, a successful pattern in this
    family has a literal S outside the holes. In particular it is proper. -/
theorem needs_S {p : Plan} {x : Term 4} {q : Pattern 4} (u : 0 < holes q)
    (w : Once.Produces (Unary.system (program p)) x q ∨
         Once.Produces (gate (program p)) x q) : Inside S (atK q) := by
  have back {t z : T} (r : Red t z) (h : Inside S z) : Inside S t := by
    induction r with
    | refl => exact h
    | cons e _ ih => exact inside_s_back e (ih h)
  have lift {t z : T} (i : Inside t z) (h : Inside S t) : Inside S z := by
    induction i with
    | here => exact h
    | left _ ih => exact .left ih
    | right _ ih => exact .right ih
  obtain ⟨_,i,_,_,r⟩ := partial_in_pattern u w
  exact lift i (back r (.left (.left .here)))

variable {A : Code} {g : Nat → Nat} {x : Term 4} {q : Pattern 4}

section Direct

variable {p : Plan} {F : T}
  (words : ∀ s, stateWord p s = track D (seed F) s)

include words

/-- The no-test and post-test estimates are local to one class.
    Other conversion classes may have unbounded word lengths. -/
private theorem short_at (a : Computes F g) {t : T}
    (f : ∀ j, Reads t j → ∃ m, ∀ n, g n = j → n < m) :
    ∃ m, ∀ s, OneInput p s t → s.length < m := by
  by_cases h : ∃ u, OneInput p u t
  · obtain ⟨u,k⟩ := h
    have fin : FiniteAt g (stateWord p u) :=
      fun j bs r => f j ⟨p,u,bs,k,r.symm⟩
    obtain ⟨m,b⟩ := rare_at a fin
    refine ⟨m,fun s e => b s ?_⟩
    rw [← words]
    exact e.compare k
  · exact ⟨0,fun s e => (h ⟨s,e⟩).elim⟩

/-- Each successful pattern for either rule, with any positive
    multiplicity, identifies a value with unbounded preimage. -/
theorem pattern_fibre_of (a : Computes F g) (u : 0 < holes q)
    (w : Once.Produces (Unary.system (program p)) x q ∨
         Once.Produces (gate (program p)) x q) :
    ∃ j, InPattern q j ∧ ∀ m, ∃ n, m ≤ n ∧ g n = j := by
  apply Classical.byContradiction
  intro none
  have few (j : Nat) (r : InPattern q j) : ∃ m, ∀ n, g n = j → n < m := by
    obtain ⟨m,b⟩ := Classical.not_forall.mp (fun l => none ⟨j,r,l⟩)
    exact ⟨m,fun n e => Nat.lt_of_not_ge fun k => b ⟨n,k,e⟩⟩
  apply required (p := p) u w
  intro t loc
  exact length_bound_of (short_at words a fun j r => few j ⟨t,loc,.inr r⟩)
    (short_at words a fun j r => few j ⟨t,loc,.inl r⟩)

/-- In the triple coding of §42 the recovered value is productive.
    No assumption on the column reader or on other rows is needed. -/
theorem pattern_row_of {c : Codes} {R : Nat → Nat → Nat → Prop}
    [∀ j k s, Decidable (R j k s)] (a : Computes F (value c R)) (u : 0 < holes q)
    (w : Once.Produces (Unary.system (program p)) x q ∨
         Once.Produces (gate (program p)) x q) :
    ∃ j, InPattern q j ∧ Productive R j := by
  obtain ⟨j,r,h⟩ := pattern_fibre_of words a u w
  refine ⟨j,r,Classical.byContradiction fun bad => ?_⟩
  obtain ⟨m,b⟩ := finite_fibre (c := c) bad
  obtain ⟨n,l,e⟩ := h m
  exact Nat.not_lt_of_ge l (b n e)

end Direct

/-- The original statements for a supplied value machine. -/
theorem pattern_fibre (a : Realizes A g) (u : 0 < holes q)
    (w : Once.Produces (Unary.system (inputTerm A)) x q ∨
         Once.Produces (gate (inputTerm A)) x q) :
    ∃ j, InPattern q j ∧ ∀ m, ∃ n, m ≤ n ∧ g n = j :=
  pattern_fibre_of (word_eq A) (evaluator_run a) u w

theorem pattern_row {c : Codes} {R : Nat → Nat → Nat → Prop}
    [∀ j k s, Decidable (R j k s)] (a : Realizes A (value c R)) (u : 0 < holes q)
    (w : Once.Produces (Unary.system (inputTerm A)) x q ∨
         Once.Produces (gate (inputTerm A)) x q) :
    ∃ j, InPattern q j ∧ Productive R j :=
  pattern_row_of (word_eq A) (evaluator_run a) u w

end Terminal
