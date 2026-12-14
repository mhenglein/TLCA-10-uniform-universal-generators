import ReadPositions

/-! A maximal singleton is a variable occurrence outside all larger
variable-headed calls. It cannot first appear during reduction. -/
namespace Selector
open WeakCL T Reading

variable {i j : Nat} {x y a b : T}

private theorem inApp (p : MaxCall (.var i) (a ⬝ b)) :
    ¬ Call a ∧ (MaxCall (.var i) a ∨ MaxCall (.var i) b) := by
  cases p with
  | left n h => exact ⟨n, .inl h⟩
  | right n h => exact ⟨n, .inr h⟩

private theorem throughApp (n : ¬ Call a)
    (p : MaxCall (.var i) a ∨ MaxCall (.var i) b) :
    MaxCall (.var i) (a ⬝ b) :=
  p.elim (.left n) (.right n)

private theorem noK : ¬ Call K := by rintro ⟨_,e⟩; cases e
private theorem noS : ¬ Call S := by rintro ⟨_,e⟩; cases e
private theorem noI : ¬ Call I := by rintro ⟨_,e⟩; cases e

theorem pullStep (e : Step true x y) (h : MaxCall (.var i) y) :
    MaxCall (.var i) x := by
  induction e with
  | i => exact .right noI h
  | k => exact .left noK (.right noK h)
  | s =>
    rcases (inApp h).2 with f | f
    · rcases (inApp f).2 with g | g
      · exact .left noS (.left noS (.right noS g))
      · exact .right noS g
    · rcases (inApp f).2 with g | g
      · exact .left noS (.right noS g)
      · exact .right noS g
  | left p ih =>
    obtain ⟨n,u⟩ := inApp h
    exact throughApp (fun c => n (c.red (.single p))) (u.imp_left ih)
  | right _ ih =>
    obtain ⟨n,u⟩ := inApp h
    exact throughApp n (u.imp_right ih)

theorem pull (e : Red x y) (h : MaxCall (.var i) y) : MaxCall (.var i) x := by
  induction e with
  | refl => exact h
  | cons p _ ih => exact pullStep p (ih h)

theorem ofAnswer (h : Red x (.var i)) : MaxCall (.var i) x :=
  pull h (.root ⟨i,rfl⟩)

def supply : T → List Nat → T
  | t, [] => t
  | t, j :: js => supply (t ⬝ .var j) js

variable {js : List Nat}

theorem beforeSupply (n : i ∉ js) (p : MaxCall (.var i) (supply x js)) :
    MaxCall (.var i) x := by
  induction js generalizing x with
  | nil => exact p
  | cons j js ih =>
    have ne : i ≠ j := fun e => n (List.mem_cons.mpr (.inl e))
    have m : i ∉ js := fun h => n (List.mem_cons.mpr (.inr h))
    rcases (inApp (ih m p)).2 with h | h
    · exact h
    · cases h
      exact (ne rfl).elim

theorem singleton (n : i ∉ js) (h : Red (supply x js) (.var i)) :
    MaxCall (.var i) x :=
  beforeSupply n (ofAnswer h)

end Selector
