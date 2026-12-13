import ChoiceGroundProfile

/-! Context existence reduces to two finite closures. -/
namespace Presentation.Choice.Nullary
open WeakCL
variable {n : Nat} {R : System n} {g : Ground R} {s : Bool}
  {a b : Term n} {P : State g} {F : State g → State g} {h : Nat}

theorem closedPath (g : Ground R) (p : Path R a b) (c : a.Closed) : b.Closed := by
  have preserve {x y : Term n} (e : Step R x y) (k : x.Closed) : y.Closed := by
    induction e with
    | @fire j xs r h =>
      clear k h
      induction r with
      | sym => trivial
      | param i => exact Fin.elim0 (Fin.cast (g j) i)
      | app _ _ l r => exact ⟨l,r⟩
    | left _ ih => exact ⟨ih k.1,k.2⟩
    | right _ ih => exact ⟨k.1,ih k.2⟩
  induction p with
  | refl => exact c
  | cons e _ ih => exact ih (preserve e c)

/-- Least closure of the symbol profiles under the binary operation. -/
inductive Real (g : Ground R) : State g → Prop
  | atom (j : Fin n) : Real g (leaf g j)
  | app {p q} : Real g p → Real g q → Real g (product p q)

theorem realize (r : Real g P) : ∃ t, t.Closed ∧ profile g t = P := by
  induction r with
  | atom i => exact ⟨.sym i,trivial,profile_leaf g i⟩
  | app _ _ l r =>
    obtain ⟨a,c,e⟩ := l
    obtain ⟨b,d,f⟩ := r
    exact ⟨a ◇ b,⟨c,d⟩,by rw [profile_product,e,f]⟩

theorem real (g : Ground R) (c : a.Closed) : Real g (profile g a) := by
  induction a with
  | param => cases c
  | sym => rw [profile_leaf]; exact .atom _
  | app _ _ l r => rw [profile_product]; exact .app (l c.1) (r c.2)

/-- Functions on finite profiles. Index 2 stands for two or more holes. -/
inductive Action (g : Ground R) : Nat → (State g → State g) → Prop
  | hole : Action g 1 id
  | fixed {p} : Real g p → Action g 0 (fun _ => p)
  | app {h k f u} : Action g h f → Action g k u →
      Action g (min 2 (h + k)) (fun p => product (f p) (u p))

theorem realizeAction (r : Action g h F) :
    ∃ p : Pattern n, min 2 (holes p) = h ∧
      ∀ t, profile g (p.fill t) = F (profile g t) := by
  induction r with
  | hole => exact ⟨.hole,rfl,fun t => rfl⟩
  | fixed x =>
    obtain ⟨a,_,e⟩ := realize x
    exact ⟨.fixed a,rfl,fun _ => e⟩
  | app _ _ l r =>
    obtain ⟨p,c,e⟩ := l
    obtain ⟨q,d,f⟩ := r
    refine ⟨.app p q,by simp only [holes]; omega,fun t => ?_⟩
    rw [Pattern.fill,profile_product,e,f]

theorem action (g : Ground R) (p : Pattern n) (c : (p.fill a).Closed) :
    ∃ f, Action g (min 2 (holes p)) f ∧
      ∀ t, profile g (p.fill t) = f (profile g t) := by
  induction p with
  | hole => exact ⟨_,.hole,fun _ => rfl⟩
  | fixed x => exact ⟨_,.fixed (real g (a := x) c),fun _ => rfl⟩
  | app p q l r =>
    obtain ⟨f,hf,e⟩ := l c.1
    obtain ⟨u,hu,d⟩ := r c.2
    have eq : min 2 (holes (.app p q)) =
        min 2 (min 2 (holes p) + min 2 (holes q)) := by rw [holes]; omega
    rw [eq]
    refine ⟨_,.app hf hu,fun t => ?_⟩
    rw [Pattern.fill,profile_product,e,d]

def Covers (g : Ground R) (s : Bool) :=
  ∃ (i : Fin n) (h : Nat) (f : State g → State g), Action g h f ∧ 0 < h ∧ (s = true → h = 1) ∧
    ∀ P, Real g P → f P ⟨.sym i,member g i⟩

theorem criterion (g : Ground R) (j : Fin n) : Admits R s ↔ Covers g s := by
  rw [symbol_iff g j]
  constructor
  · rintro ⟨i,p,u,o,gen⟩
    obtain ⟨f,hf,e⟩ := action g p (closedPath g (gen (.sym j) trivial) trivial)
    refine ⟨i,_,f,hf,by omega,fun h => by rw [o h]; rfl,fun P hp => ?_⟩
    obtain ⟨t,c,rfl⟩ := realize hp
    rw [← e t]
    exact gen t c
  · rintro ⟨i,k,f,hf,u,o,gen⟩
    obtain ⟨p,h,e⟩ := realizeAction hf
    refine ⟨i,p,by omega,fun hs => by have := o hs; omega,fun t c => ?_⟩
    have r := gen _ (real g c)
    rw [← e t] at r
    exact r

end Presentation.Choice.Nullary
