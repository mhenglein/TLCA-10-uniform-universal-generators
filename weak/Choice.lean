import Classification

/-! A fresh choice is made at each contraction. The arity of a symbol
    is fixed. The list may also be empty, giving an inert symbol. -/
namespace Presentation.Choice
open WeakCL

structure System (n : Nat) where
  arity : Fin n → Nat
  bodies : (j : Fin n) → List (Tree n (Fin (arity j)))

variable {n : Nat} {R : System n} {x y z w : Term n}

inductive Step (R : System n) : Term n → Term n → Prop
  | fire (j : Fin n) (xs : Fin (R.arity j) → Term n) {r : Tree n (Fin (R.arity j))} :
      r ∈ R.bodies j → Step R (applyAll Tree.app (.sym j) xs) (subst xs r)
  | left {a b c : Term n} : Step R a b → Step R (a ◇ c) (b ◇ c)
  | right {a b c : Term n} : Step R a b → Step R (c ◇ a) (c ◇ b)

abbrev Path (R : System n) := Star (Step R)

theorem pair (r : Path R x y) (s : Path R z w) : Path R (x ◇ z) (y ◇ w) :=
  (r.map (· ◇ z) (fun e => .left e)).trans (s.map (y ◇ ·) (fun e => .right e))

def holes : Pattern n → Nat
  | .fixed _ => 0
  | .hole => 1
  | .app p q => holes p + holes q

theorem uses (p : Pattern n) : p.uses ↔ 0 < holes p := by
  induction p with
  | fixed | hole => simp [Pattern.uses,holes]
  | app _ _ l r => rw [Pattern.uses,l,r,holes]; omega

/-- With single = true, require exactly one hole. In either case we
    can require a nontrivial application at the root by appending a sibling. -/
def Admits (R : System n) (single : Bool) :=
  ∃ (x : Term n) (p : Pattern n), 0 < holes p ∧ (single = true → holes p = 1) ∧
    ∀ t, t.Closed → Path R x (p.fill t)

abbrev Uniform (R : System n) := Admits R false
abbrev Single (R : System n) := Admits R true

theorem proper (R : System n) (s : Bool) : Admits R s ↔
    ∃ (x : Term n) (p q : Pattern n), 0 < holes (.app p q) ∧
      (s = true → holes (.app p q) = 1) ∧
      ∀ t, t.Closed → Path R x (p.fill t ◇ q.fill t) := by
  constructor
  · rintro ⟨x,p,u,h,g⟩
    exact ⟨x ◇ .param 0,p,.fixed (.param 0),u,h,fun t c => pair (g t c) .refl⟩
  · rintro ⟨x,p,q,u,h,g⟩
    exact ⟨x,.app p q,u,h,g⟩

theorem single_uniform (h : Single R) : Uniform R := by
  obtain ⟨x,p,u,_,g⟩ := h
  exact ⟨x,p,u,by simp,g⟩

def deterministic (A : Rules n) : System n := ⟨A.arity,fun j => [A.rhs j]⟩

theorem deterministic_path (A : Rules n) :
    Path (deterministic A) x y ↔ Presentation.Path A x y := by
  constructor
  · intro p
    refine p.bind ?_
    intro a b e
    apply Star.single
    induction e with
    | @fire j xs r h =>
      have eq : r = A.rhs j := List.mem_singleton.mp h
      cases eq
      exact .fire j xs
    | left _ ih => exact .left ih
    | right _ ih => exact .right ih
  · intro p
    refine p.bind ?_
    intro a b e
    apply Star.single
    induction e with
    | fire j xs => exact .fire (R := deterministic A) j xs (r := A.rhs j) (List.mem_singleton.mpr rfl)
    | left _ ih => exact .left ih
    | right _ ih => exact .right ih

theorem deterministic_iff (A : Rules n) (s : Bool) :
    Admits (deterministic A) s ↔ Presentation.Uniform A := by
  constructor
  · rintro ⟨x,p,u,_,g⟩
    exact ⟨x,p,(uses _).mpr u,fun t c => (deterministic_path A).mp (g t c)⟩
  · intro h
    obtain ⟨x,a,_,g⟩ := Presentation.proper_iff.mpr h
    exact ⟨x,.app .hole (.fixed a),Nat.zero_lt_one,fun _ => rfl,
      fun t c => (deterministic_path A).mpr (g t c)⟩

theorem empty (R : System 0) (s : Bool) : Admits R s := by
  refine ⟨.param 0,.hole,Nat.zero_lt_one,fun _ => rfl,fun t c => False.elim ?_⟩
  induction t with
  | param => cases c
  | sym j => exact Fin.elim0 j
  | app _ _ l _ => exact l c.1

end Presentation.Choice
