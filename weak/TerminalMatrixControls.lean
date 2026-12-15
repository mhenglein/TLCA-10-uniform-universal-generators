import TerminalMatrix

/-! Positive, negative and boundary cases for the direct compiler. -/
namespace Terminal.Matrix.Controls
open WeakCL T Presentation Presentation.Choice Four
open Prim (holds zero one proj args3 neg)
open Coding (codes)

theorem accepts (e k : Nat) :
    Once.Produces (Unary.system (input zero e)) Concrete.source (Concrete.pattern 0 k) ∧
    Once.Produces (gate (input zero e)) Concrete.source (Concrete.pattern 0 k) :=
  (reduction zero e).produce _ (fun _ => ⟨0,rfl⟩) k

/-- The positive proof reaches the unresolved symbol literally, twice. -/
theorem switches (e : Nat) :
    let t := (Concrete.pattern 0 1).fill (put Z)
    Path (Unary.system (input zero e)) Concrete.source t ∧
    Path (gate (input zero e)) Concrete.source t :=
  ⟨(accepts e 1).1 _ (put_closed Z),(accepts e 1).2 _ (put_closed Z)⟩

theorem rejects (e : Nat) (single : Bool) :
    ¬ Admits (Unary.system (input one e)) single ∧
    ¬ Admits (gate (input one e)) single := by
  have bad : ¬ ∃ j, Productive (holds one e) j := by
    rintro ⟨j,h⟩
    obtain ⟨s,u⟩ := h 0
    exact Nat.succ_ne_zero 0 u
  have a := existence one e single
  exact ⟨fun w => bad (a.1.mp w),fun w => bad (a.2.mp w)⟩

/-- A row can pass the first column without being productive. -/
theorem missed (e : Nat) (single : Bool) :
    holds (proj 1) e 0 0 0 ∧ ¬ Admits (gate (input (proj 1) e)) single := by
  refine ⟨rfl,fun w => ?_⟩
  obtain ⟨_,h⟩ := (existence (proj 1) e single).2.mp w
  obtain ⟨_,u⟩ := h 1
  exact Nat.succ_ne_zero 0 u

/-- neg(proj 2) holds precisely on nonzero rows. -/
theorem nonzero (e k : Nat) :
    ¬ Productive (holds (neg (proj 2)) e) 0 ∧
    Once.Produces (Unary.system (input (neg (proj 2)) e)) Concrete.source (Concrete.pattern 1 k) ∧
    Once.Produces (gate (input (neg (proj 2)) e)) Concrete.source (Concrete.pattern 1 k) := by
  refine ⟨?_,(reduction _ _).produce _ (fun _ => ⟨0,rfl⟩) k⟩
  intro h
  obtain ⟨_,u⟩ := h 0
  exact Nat.succ_ne_zero 0 u

/-- Only the numeric parameter varies. Both pair tests decide e = 0. -/
theorem parameter (e k : Nat) :
    let m := input (Prim.rowZero (proj 2)) e
    (Once.Produces (Unary.system m) Concrete.source (Concrete.pattern 0 k) ↔ e = 0) ∧
    (Once.Produces (gate m) Concrete.source (Concrete.pattern 0 k) ↔ e = 0) := by
  have b : (∀ n, ∃ s, (proj 2).run (args3 e n s) = 0) ↔ e = 0 := by
    constructor
    · intro h
      obtain ⟨_,w⟩ := h 0
      exact w
    · exact fun h _ => ⟨0,h⟩
  have a := testing (proj 2) e k
  exact ⟨a.1.trans b,a.2.trans b⟩

/-- Test s > 0 on row 2 and column 0. Bounds 0, 1 and 2 give codes
    3, 19 and 35. Exactly the middle code must return 2. -/
def positiveTime : Prim 4 := neg (proj 0)

private theorem result (a : Nat) :
    value codes (holds positiveTime 0) (codes.index 2 0 a) =
      if (Prim.leastBound positiveTime).run (Prim.args4 0 2 0 a) = 0
      then 2 else codes.index 2 0 a := by
  rw [← select,codes.row_index,codes.col_index,codes.bound_index,Prim.choose_run]

theorem boundary :
    let F := evaluator positiveTime 0
    Red (F ⬝ num 3) (payload 3) ∧ Red (F ⬝ num 19) (payload 2) ∧
      Red (F ⬝ num 35) (payload 35) := by
  have run (a : Nat) := computes positiveTime 0 (codes.index 2 0 a)
  simp only [result] at run
  exact ⟨run 0,run 1,run 2⟩

end Terminal.Matrix.Controls
