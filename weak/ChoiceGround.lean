import Choice

/-! Source descent for an alphabet of nullary symbols. -/
namespace Presentation.Choice
open WeakCL
variable {n : Nat} {R : System n} {a b x y : Term n} {s : Bool}

def Ground (R : System n) : Prop := ∀ j, R.arity j = 0

namespace Nullary

def args (g : Ground R) (j : Fin n) : Fin (R.arity j) → Term n :=
  fun i => Fin.elim0 (Fin.cast (g j) i)

def body (g : Ground R) (j : Fin n) (r : Tree n (Fin (R.arity j))) := subst (args g j) r

private theorem zeroCall (j : Fin n) {m : Nat} (h : m = 0) (xs : Fin m → Term n) :
    applyAll Tree.app (.sym j) xs = .sym j := by
  subst m
  rfl

inductive Edge (g : Ground R) : Term n → Term n → Prop
  | fire (j : Fin n) {r : Tree n (Fin (R.arity j))} :
      r ∈ R.bodies j → Edge g (.sym j) (body g j r)

theorem Edge.step {g : Ground R} (e : Edge g x y) : Step R x y := by
  cases e with
  | fire j h =>
    have f := Step.fire (R := R) j (args g j) h
    rw [zeroCall j (g j)] at f
    exact f

inductive Shape (g : Ground R) : Term n → Term n → Prop
  | fire {j r} : r ∈ R.bodies j → Shape g (.sym j) (body g j r)
  | left {p q a} : Step R p q → Shape g (p ◇ a) (q ◇ a)
  | right {p q a} : Step R p q → Shape g (a ◇ p) (a ◇ q)

theorem shape (g : Ground R) (e : Step R x y) : Shape g x y := by
  cases e with
  | fire j xs h =>
    have eq : xs = args g j := by
      funext i
      exact Fin.elim0 (Fin.cast (g j) i)
    rw [zeroCall j (g j),eq]
    exact .fire h
  | left e => exact .left e
  | right e => exact .right e

theorem splitApp (g : Ground R) (p : Path R (a ◇ b) y) :
    ∃ u v, y = u ◇ v ∧ Path R a u ∧ Path R b v := by
  generalize he : a ◇ b = t at p
  induction p generalizing a b with
  | refl => exact ⟨a,b,he.symm,.refl,.refl⟩
  | cons e _ ih =>
    subst_vars
    cases shape g e with
    | left r =>
      obtain ⟨u,v,h,s,q⟩ := ih rfl
      exact ⟨u,v,h,.cons r s,q⟩
    | right r =>
      obtain ⟨u,v,h,s,q⟩ := ih rfl
      exact ⟨u,v,h,s,.cons r q⟩

theorem splitPair (g : Ground R) (p : Path R (a ◇ b) (x ◇ y)) :
    Path R a x ∧ Path R b y := by
  obtain ⟨u,v,e,l,r⟩ := splitApp g p
  cases e
  exact ⟨l,r⟩

def Witness (R : System n) (s : Bool) (x : Term n) :=
  ∃ p : Pattern n, 0 < holes p ∧ (s = true → holes p = 1) ∧
    ∀ t, t.Closed → Path R x (p.fill t)

private theorem stuck (g : Ground R) {k : Nat} (h : Path R (.param k) x) :
    Tree.param k = x := by
  cases h with
  | refl => rfl
  | cons e _ => cases shape g e

theorem descends (g : Ground R) (j : Fin n) (h : Witness R s x) :
    ∃ i, Witness R s (.sym i) := by
  induction x with
  | sym i => exact ⟨i,h⟩
  | param i =>
    obtain ⟨p,u,_,gen⟩ := h
    have r := stuck g (gen (.sym j) trivial)
    cases p with
    | fixed => cases u
    | hole => cases r
    | app => cases r
  | app a b l r =>
    obtain ⟨p,u,o,gen⟩ := h
    cases p with
    | fixed => cases u
    | hole =>
      obtain ⟨_,_,e,_⟩ := splitApp g (gen (.sym j) trivial)
      cases e
    | app p q =>
      simp only [holes] at u o
      by_cases hp : 0 < holes p
      · exact l ⟨p,hp,fun e => by have := o e; omega,fun t c => (splitPair g (gen t c)).1⟩
      · exact r ⟨q,by omega,fun e => by have := o e; omega,
          fun t c => (splitPair g (gen t c)).2⟩

theorem symbol_iff (g : Ground R) (j : Fin n) :
    Admits R s ↔ ∃ i, Witness R s (.sym i) := by
  constructor
  · rintro ⟨x,h⟩
    exact descends g j (x := x) h
  · rintro ⟨i,h⟩
    exact ⟨.sym i,h⟩

end Nullary
end Presentation.Choice
