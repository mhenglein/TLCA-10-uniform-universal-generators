import RowStage

/-! The printer always starts the chooser at zero. The chosen input
    remains visible as a permanent number of frame symbols. -/
namespace Signal
open WeakCL Key
variable {n : Nat} {p : Program n} {x y w : T n} {j i b K : Nat}

def selecting (i : Nat) (w : T n) :=
  ♯choose ⋄ w ⋄ stack (List.replicate i false)

inductive Guard (p : Program n) (j : Nat) : T n → Prop
  | picking {i : Nat} {w : T n} : Prefix j w → Guard p j (wrap i (selecting i w))
  | running {i : Nat} {w x : T n} : Prefix j w → Path p (machine (initial p i) w) x →
      Guard p j (wrap i x)

theorem stripFrame (e : Step p (wrap i x) y) :
    ∃ z, y = wrap i z ∧ Step p x z := by
  induction i generalizing y with
  | zero => exact ⟨_,rfl,e⟩
  | succ i ih =>
    cases e with
    | left e => cases e
    | right e =>
      obtain ⟨z,rfl,h⟩ := ih e
      exact ⟨z,rfl,h⟩

theorem frameRight (i : Nat) (x : T n) : wrap i (♯frame ⋄ x) = wrap (i+1) x := by
  induction i with
  | zero => rfl
  | succ _ ih => exact congrArg (♯frame ⋄ ·) ih

theorem Guard.step (h : Guard p j x) (e : Step p x y) : Guard p j y := by
  cases h with
  | @picking i w g =>
    obtain ⟨z,rfl,r⟩ := stripFrame e
    cases r with
    | inc =>
      rw [frameRight]
      exact .picking (i := i+1) g
    | beginRun => exact .running g .refl
    | left u =>
      cases u with
      | left v => cases v
      | right v => exact .picking (g.step v)
    | right u => exact (stackStill u).elim
  | running g q =>
    obtain ⟨z,rfl,u⟩ := stripFrame e
    exact .running g (q.trans (.single u))

theorem wrapLight (i : Nat) (x : T n) : light (wrap i x) = i + light x := by
  induction i with
  | zero => simp [wrap]
  | succ i ih => simp only [wrap,light,ih]; omega

theorem Guard.bound (h : Guard p j x)
    (cap : ∀ i ≤ K, Bounded p (initial p i) b) (small : light x ≤ K) : j ≤ b+K := by
  cases h with
  | picking g =>
    have := g.size
    rw [wrapLight] at small
    simp only [selecting,light] at small
    omega
  | @running i w t g path =>
    rw [wrapLight] at small
    have := machineBound (cap i (by omega)) g path
    omega

end Signal
