import ReadPath

/-! Coverage is exactly the absence of a free reading in a maximal call.
A hidden term has an ordinary covered reduct, even if it is not covered. -/
namespace Reading
open WeakCL T

/-- A variable-headed call with a reading, outside all larger calls. -/
inductive Visible (i : Nat) : T → Prop where
  | here {x} : Call x → Reads i x → Visible i x
  | left {x y} : ¬ Call (x ⬝ y) → Visible i x → Visible i (x ⬝ y)
  | right {x y} : ¬ Call (x ⬝ y) → Visible i y → Visible i (x ⬝ y)

/-- A presentation may use smaller calls than the maximal ones. -/
inductive Covered (i : Nat) : T → Prop where
  | k : Covered i K
  | s : Covered i S
  | id : Covered i I
  | call {x} : Call x → (¬ Reads i x) → Covered i x
  | app {x y} : Covered i x → Covered i y → Covered i (x ⬝ y)

def Hidden (i : Nat) (x : T) := ∃ u, Red x u ∧ Covered i u

variable {i j : Nat} {x y a b c u : T}

theorem Covered.ofAvoid (h : Avoid i x) : Covered i x := by
  induction x with
  | K => exact .k
  | S => exact .s
  | I => exact .id
  | var => exact .call ⟨_,rfl⟩ h.unread
  | app _ _ l r => exact .app (l h.1) (r h.2)

theorem Covered.split (g : Covered i (x ⬝ y)) (nc : ¬ Call x) :
    Covered i x ∧ Covered i y := by
  cases g with
  | call f => exact (nc f).elim
  | app p q => exact ⟨p,q⟩

private theorem noK : ¬ Call K := by rintro ⟨_,g⟩; cases g
private theorem noS : ¬ Call S := by rintro ⟨_,g⟩; cases g

theorem Covered.step (g : Covered i x) (e : Step true x y) : Covered i y := by
  induction g generalizing y with
  | k | s | id => cases e
  | call h n => exact .call (h.red (.single e)) (fun q => n (.path (.single e) q))
  | app l r ih jh =>
    cases e with
    | left d => exact .app (ih d) r
    | right d => exact .app l (jh d)
    | i => exact r
    | k => exact (l.split noK).2
    | s =>
      obtain ⟨h,f⟩ := l.split noS
      exact .app (.app (h.split noS).2 r) (.app f r)

theorem Covered.red (g : Covered i x) (r : Red x y) : Covered i y := by
  induction r with
  | refl => exact g
  | cons e _ ih => exact ih (g.step e)

private theorem denied (g : Covered i x) (e : tip x = .var i) : False := by
  induction g with
  | call _ h => exact h (.hit e)
  | app _ _ ih _ => exact ih e
  | _ => cases e

private theorem fromArg (h : Covered i x) (f : Call x)
    (a' : Operand a x) (r : Reads i a) : Covered i a := by
  induction a' with
  | last =>
    cases h with
    | call q n => exact (n (.select q .last r)).elim
    | app _ b => exact b
  | prev p ih =>
    cases h with
    | call q n => exact (n (.select q (.prev p) r)).elim
    | app l => exact ih l f

theorem Covered.unread (g : Covered i x) (p : Reads i x) : False := by
  induction p with
  | hit e => exact denied g e
  | path r _ ih => exact ih (g.red r)
  | supply h _ ih => exact ih (.app g (.ofAvoid h))
  | select h a p ih => exact ih (fromArg g h a p)

theorem covered_iff : Covered i x ↔ ¬ Visible i x := by
  constructor
  · intro g h
    induction h with
    | here _ p => exact g.unread p
    | left nc _ ih => exact ih (g.split nc).1
    | right nc _ ih => exact ih (g.split nc).2
  · intro h
    induction x with
    | K => exact .k
    | S => exact .s
    | I => exact .id
    | var => exact .call ⟨_,rfl⟩ (fun p => h (.here ⟨_,rfl⟩ p))
    | app x y l r =>
      by_cases f : Call (x ⬝ y)
      · exact .call f (fun p => h (.here f p))
      · exact .app (l (fun p => h (.left f p))) (r (fun p => h (.right f p)))

theorem Hidden.app (l : Hidden i x) (r : Hidden i y) : Hidden i (x ⬝ y) := by
  obtain ⟨_,p,g⟩ := l
  obtain ⟨_,q,h⟩ := r
  exact ⟨_,p.app q,.app g h⟩

theorem Hidden.red (h : Hidden i x) (p : Red x y) : Hidden i y := by
  obtain ⟨_,q,g⟩ := h
  obtain ⟨_,l,r⟩ := p.join q
  exact ⟨_,l,g.red r⟩

theorem Hidden.unread (h : Hidden i x) (r : Reads i x) : False := by
  obtain ⟨_,q,g⟩ := h
  exact g.unread (r.red q)

private theorem spineRed (p : Spine Red x y) : Red x y := by
  induction p with
  | app _ r ih => exact ih.app r
  | _ => exact .refl

/-- No reduction can change the outer split of an idle primitive prefix. -/
theorem Hidden.split (h : Hidden i (x ⬝ y)) (nc : ¬ Call x)
    (idle : ¬ ∃ t, Head (x ⬝ y) t) : Hidden i x ∧ Hidden i y := by
  obtain ⟨_,r,g⟩ := h
  cases spineOfIdle idle r with
  | app p q =>
    obtain ⟨l,t⟩ := g.split (fun ⟨k,e⟩ => nc ⟨k,(sameTip p).trans e⟩)
    exact ⟨⟨_,spineRed p,l⟩,_,q,t⟩

end Reading
