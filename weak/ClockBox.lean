import ClockColors

/-! A slot with immutable partial ancestors. Mixed steps may compute
    inside its contents. Once entirely black, the slot freezes under
    all white steps. No normalization is used elsewhere in the term. -/
namespace Clock
open WeakCL T
variable {a b c u v x y z : T} {m : Bool}

def Black : T → Prop
  | .var _ => True
  | a ⬝ b => Black a ∧ Black b
  | _ => False

theorem painted (t : T) : Black (paint t) := by
  induction t with
  | app _ _ l r => exact ⟨l,r⟩
  | _ => trivial

theorem blackRound (p : Round m x y) (h : Black x) : Black y := by
  induction p with
  | refl => exact h
  | app _ _ l r => exact ⟨l h.1,r h.2⟩
  | k => exact h.1.2
  | s => exact ⟨⟨h.1.1.2,h.2⟩,h.1.2,h.2⟩
  | i => exact h.2
  | bk => exact h.1.2
  | bs => exact ⟨⟨h.1.1.2,h.2⟩,h.1.2,h.2⟩
  | bi => exact h.2

theorem blackRun (p : Run m x y) (h : Black x) : Black y := by
  induction p with
  | refl => exact h
  | cons e _ ih => exact ih (blackRound e h)

theorem frozen (h : Black x) (p : Red x y) : y = x := by
  have no {a b} (s : Step true a b) (g : Black a) : False := by
    induction s with
    | k => exact g.1.1
    | s => exact g.1.1.1
    | i => exact g.1
    | left _ ih => exact ih g.1
    | right _ ih => exact ih g.2
  cases p with
  | refl => rfl
  | cons e => exact (no e h).elim

def box (a b c u : T) := S ⬝ (S ⬝ a ⬝ (S ⬝ b ⬝ (K ⬝ u))) ⬝ c

private theorem pair (p : Round m (S ⬝ a ⬝ b) y) :
    ∃ s t, y = S ⬝ s ⬝ t ∧ Round m a s ∧ Round m b t := by
  cases p with
  | refl => exact ⟨_,_,rfl,.refl,.refl⟩
  | app f r =>
    cases f with
    | refl => exact ⟨_,_,rfl,.refl,r⟩
    | app e l => cases e; exact ⟨_,_,rfl,l,r⟩

private theorem keep (p : Round m (K ⬝ u) y) :
    ∃ v, y = K ⬝ v ∧ Round m u v := by
  cases p with
  | refl => exact ⟨_,rfl,.refl⟩
  | app e r => cases e; exact ⟨_,rfl,r⟩

theorem survive (p : Run m (box a b c u) y) :
    ∃ s t w v, y = box s t w v ∧ Run m u v := by
  generalize eq : box a b c u = x at p
  induction p generalizing a b c u with
  | refl => exact ⟨_,_,_,_,eq.symm,.refl⟩
  | cons e _ ih =>
    subst_vars
    obtain ⟨_,c',rfl,f,_⟩ := pair e
    obtain ⟨a',_,rfl,_,g⟩ := pair f
    obtain ⟨b',_,rfl,_,h⟩ := pair g
    obtain ⟨u',rfl,j⟩ := keep h
    obtain ⟨_,_,_,_,v,r⟩ := ih (a := a') (b := b') (c := c') (u := u') rfl
    exact ⟨_,_,_,_,v,.cons j r⟩

def Output (x u : T) := Black u ∧ ∃ a b c, Red x (box a b c u)

private theorem uniqueBox (p : Red (box a b c u) y) (h : Black u) :
    ∃ s t w, y = box s t w u := by
  obtain ⟨s,t,w,v,e,r⟩ := survive (white.mpr p)
  exact ⟨s,t,w,e.trans (congrArg (box s t w) (frozen h (white.mp r)))⟩

theorem unique (p : Output x u) (q : Output x v) : u = v := by
  obtain ⟨h,_,_,_,g⟩ := p
  obtain ⟨j,_,_,_,r⟩ := q
  obtain ⟨_,l,t⟩ := g.join r
  obtain ⟨_,_,_,e⟩ := uniqueBox l h
  obtain ⟨_,_,_,f⟩ := uniqueBox t j
  have same := e.symm.trans f
  simp only [box,T.app.injEq] at same
  grind

/-- A bounded endpoint on the ordinary path stores a literal output
    of the black payload on some lift of that endpoint. -/
theorem extract (p : Red x (box a b c u)) (h : Black u)
    (q : Red (erase x) z) :
    ∃ y v, erase y = z ∧ Output y v ∧ Red (erase u) (erase v) := by
  obtain ⟨y,r,e⟩ := liftPath q rfl
  obtain ⟨_,s,t⟩ := commute p r
  obtain ⟨a',b',c',v,rfl,i⟩ := survive s
  exact ⟨y,v,e,⟨blackRun i h,a',b',c',t⟩,forget i⟩

end Clock
