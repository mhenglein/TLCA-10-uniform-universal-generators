import TerminalNormalSize

/-! Controls for literal syntax, both selectors, both truth values and
    a productive row other than zero. -/
namespace Terminal.NormalInput.Controls
open WeakCL T Presentation Presentation.Choice Four
open Prim (holds zero one proj neg)

theorem two : Red (reader ⬝ (S ⬝ (S ⬝ K))) (num 2) := decode 2

theorem start (f : Prim 4) :
    Normal ((context f).plug K) ∧
    Red ((context f).plug K ⬝ K) (initial (Matrix.plan f 0)) ∧
    Red ((context f).plug K ⬝ (K ⬝ I)) reset :=
  ⟨(normal f 0).2,choose f 0⟩

theorem switches (e : Nat) :
    let t := (Concrete.pattern 0 1).fill (put Z)
    Path (Unary.system (input zero e)) Concrete.source t ∧
    Path (gate (input zero e)) Concrete.source t := by
  have pos := (reduction zero e).produce 0 (fun _ => ⟨0,rfl⟩) 1
  exact ⟨pos.1 _ (put_closed Z),pos.2 _ (put_closed Z)⟩

theorem rejects (e : Nat) (single : Bool) :
    ¬ Admits (Unary.system (input one e)) single ∧
    ¬ Admits (gate (input one e)) single := by
  have no : ¬ ∃ j, Productive (holds one e) j := by
    rintro ⟨_,h⟩
    obtain ⟨_,r⟩ := h 0
    exact Nat.succ_ne_zero 0 r
  have a := existence one e single
  exact ⟨fun w => no (a.1.mp w),fun w => no (a.2.mp w)⟩

theorem nonzero (e k : Nat) :
    ¬ Productive (holds (neg (proj 2)) e) 0 ∧
    Once.Produces (Unary.system (input (neg (proj 2)) e)) Concrete.source (Concrete.pattern 1 k) ∧
    Once.Produces (gate (input (neg (proj 2)) e)) Concrete.source (Concrete.pattern 1 k) := by
  refine ⟨?_,(reduction _ _).produce _ (fun _ => ⟨0,rfl⟩) k⟩
  intro h
  obtain ⟨_,u⟩ := h 0
  exact Nat.succ_ne_zero 0 u

/-- With f fixed, K succeeds and the very next chain S K fails.
    Both truth values concern the same fixed source and pattern. -/
theorem parameter (e k : Nat) :
    let m := (context (Prim.rowZero (proj 2))).plug (chain e)
    (Once.Produces (Unary.system m) Concrete.source (Concrete.pattern 0 k) ↔ e = 0) ∧
    (Once.Produces (gate m) Concrete.source (Concrete.pattern 0 k) ↔ e = 0) := by
  have p : (∀ n, ∃ s, (proj 2).run (Prim.args3 e n s) = 0) ↔ e = 0 := by
    constructor
    · intro h
      obtain ⟨_,w⟩ := h 0
      exact w
    · exact fun h _ => ⟨0,h⟩
  have a := testing (proj 2) e k
  exact ⟨a.1.trans p,a.2.trans p⟩

end Terminal.NormalInput.Controls
