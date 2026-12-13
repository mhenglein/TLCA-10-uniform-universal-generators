import ChoiceGround

/-! A finite bottom-up algebra of predecessor sets. -/
namespace Presentation.Choice.Nullary
open WeakCL
variable {n : Nat} {R : System n} {g : Ground R} {a b x y t : Term n}

def parts : Term n → List (Term n)
  | .app p q => (p ◇ q) :: (parts p ++ parts q)
  | t => [t]

def sources (g : Ground R) : List (Term n) :=
  (List.finRange n).flatMap fun j => Tree.sym j :: (R.bodies j).map (body g j)

def pool (g : Ground R) := (sources g).flatMap parts

theorem inPool {x : Term n} (h : x ∈ sources g) : x ∈ pool g := by
  apply List.mem_flatMap.mpr
  exact ⟨x,h,by cases x <;> exact .head _⟩

theorem member (g : Ground R) (i : Fin n) : Tree.sym i ∈ pool g :=
  inPool (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,.head _⟩)

theorem bodies_in (e : Edge g x y) : y ∈ pool g := by
  cases e with
  | fire j h =>
    exact inPool (List.mem_flatMap.mpr
      ⟨j,List.mem_finRange _,.tail _ (List.mem_map.mpr ⟨_,h,rfl⟩)⟩)

theorem children (h : a ◇ b ∈ pool g) : a ∈ pool g ∧ b ∈ pool g := by
  have both : ∀ t, a ◇ b ∈ parts t → a ∈ parts t ∧ b ∈ parts t := by
    intro t
    induction t with
    | sym | param => simp [parts]
    | app f u l r =>
      simp only [parts,List.mem_cons,List.mem_append]
      rintro (e|h|h)
      · cases e
        exact ⟨.inr (.inl (by cases a <;> exact .head _)),
          .inr (.inr (by cases b <;> exact .head _))⟩
      · exact ⟨.inr (.inl (l h).1),.inr (.inl (l h).2)⟩
      · exact ⟨.inr (.inr (r h).1),.inr (.inr (r h).2)⟩
  obtain ⟨t,m,h⟩ := List.mem_flatMap.mp h
  exact ⟨List.mem_flatMap.mpr ⟨t,m,(both t h).1⟩,List.mem_flatMap.mpr ⟨t,m,(both t h).2⟩⟩

abbrev Top (g : Ground R) := Star (Edge g)

theorem topPath (p : Top g x y) : Path R x y := p.map id (fun e => e.step)

theorem inside (p : Top g x y) (h : x ∈ pool g) : y ∈ pool g := by
  induction p with
  | refl => exact h
  | cons e _ ih => exact ih (bodies_in e)

/-- A path fires at the root until it stops or exposes a permanent application. -/
theorem expose (g : Ground R) (p : Path R x y) :
    Top g x y ∨ ∃ a b u v, Top g x (a ◇ b) ∧ y = u ◇ v ∧ Path R a u ∧ Path R b v := by
  induction p with
  | refl => exact .inl .refl
  | cons e p ih =>
    cases shape g e with
    | fire r =>
      rcases ih with h|⟨a,b,u,v,h,f,l,t⟩
      · exact .inl (.cons (.fire _ r) h)
      · exact .inr ⟨a,b,u,v,.cons (.fire _ r) h,f,l,t⟩
    | left h =>
      obtain ⟨u,v,f,l,r⟩ := splitApp g p
      exact .inr ⟨_,_,u,v,.refl,f,.cons h l,r⟩
    | right h =>
      obtain ⟨u,v,f,l,r⟩ := splitApp g p
      exact .inr ⟨_,_,u,v,.refl,f,l,.cons h r⟩

abbrev State (g : Ground R) := {q : Term n // q ∈ pool g} → Prop

def profile (g : Ground R) (t : Term n) : State g := fun q => Path R q.val t

def leaf (g : Ground R) (j : Fin n) : State g := fun q => Top g q.val (.sym j)

def product (P Q : State g) : State g := fun q =>
  ∃ a b : {t : Term n // t ∈ pool g}, Top g q.val (a.val ◇ b.val) ∧ P a ∧ Q b

theorem profile_leaf (g : Ground R) (j : Fin n) : profile g (.sym j) = leaf g j := by
  funext q
  apply propext
  constructor
  · intro p
    rcases expose g p with r|⟨_,_,_,_,_,h,_⟩
    · exact r
    · cases h
  · exact fun e => topPath e

theorem profile_product (g : Ground R) (x y : Term n) :
    profile g (x ◇ y) = product (profile g x) (profile g y) := by
  funext q
  apply propext
  constructor
  · intro p
    rcases expose g p with e|⟨a,b,u,v,e,h,l,r⟩
    · obtain ⟨m,n⟩ := children (inside e q.property)
      exact ⟨⟨x,m⟩,⟨y,n⟩,e,.refl,.refl⟩
    · cases h
      obtain ⟨m,n⟩ := children (inside e q.property)
      exact ⟨⟨a,m⟩,⟨b,n⟩,e,l,r⟩
  · rintro ⟨a,b,e,l,r⟩
    exact (topPath e).trans (pair l r)

end Presentation.Choice.Nullary
