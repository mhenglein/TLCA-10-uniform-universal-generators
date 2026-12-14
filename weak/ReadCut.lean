import ReadCover

/-!
A prefix that has lost access to i can be marked as a whole. No such
mark contains the later name j. An inspection may freely descend to
either child, but entering a mark then loses j permanently.
-/
namespace Reading
open WeakCL T

/-- Arbitrary ordinary paths, subtree moves, and further arguments
avoiding both names. This permits more than the inspections of §30. -/
inductive Inspect (i j : Nat) : T → T → Prop where
  | start {x} : Inspect i j x x
  | path {x y z} : Inspect i j x y → Red y z → Inspect i j x z
  | left {x a b} : Inspect i j x (a ⬝ b) → Inspect i j x a
  | right {x a b} : Inspect i j x (a ⬝ b) → Inspect i j x b
  | supply {x y a} : Inspect i j x y → Avoid i a → Avoid j a → Inspect i j x (y ⬝ a)

private inductive Built (i j : Nat) : T → Prop where
  | plain {x} : Avoid i x → Built i j x
  | box {x} : Hidden i x → Avoid j x → Built i j x
  | app {x y} : Built i j x → Built i j y → Built i j (x ⬝ y)

variable {i j : Nat} {x y a b t u : T}

private theorem Built.hidden (h : Built i j x) : Hidden i x := by
  induction h with
  | plain p => exact ⟨_,.refl,.ofAvoid p⟩
  | box g => exact g
  | app _ _ l r => exact l.app r

/-- Open a marked prefix only when a redex actually needs its split. -/
private theorem Built.split (h : Built i j (a ⬝ b)) (nc : ¬ Call a)
    (idle : ¬ ∃ t, Head (a ⬝ b) t) : Built i j a ∧ Built i j b := by
  cases h with
  | plain g => exact ⟨.plain g.1,.plain g.2⟩
  | box p q =>
    obtain ⟨l,r⟩ := p.split nc idle
    exact ⟨.box l q.1,.box r q.2⟩
  | app p q => exact ⟨p,q⟩

private theorem Built.step (h : Built i j x) (e : Step true x y) : Built i j y := by
  induction h generalizing y with
  | plain g => exact .plain (g.step e)
  | box p q => exact .box (p.red (.single e)) (q.step e)
  | app l r ih jh =>
    cases e with
    | left f => exact .app (ih f) r
    | right f => exact .app l (jh f)
    | i => exact r
    | k =>
      apply (l.split ?_ ?_).2
      · rintro ⟨_,eq⟩; cases eq
      · rintro ⟨_,g⟩; cases g with | left f => cases f
    | s =>
      have f := l.split (by rintro ⟨_,eq⟩; cases eq) (by
        rintro ⟨_,g⟩
        cases g with | left h => cases h with | left k => cases k)
      have g := f.1.split (by rintro ⟨_,eq⟩; cases eq) (by
        rintro ⟨_,h⟩
        cases h with | left k => cases k)
      exact .app (.app g.2 r) (.app f.2 r)

private theorem Built.red (h : Built i j x) (p : Red x y) : Built i j y := by
  induction p with
  | refl => exact h
  | cons e _ ih => exact ih (h.step e)

private theorem Built.down (h : Built i j (a ⬝ b)) :
    (Built i j a ∨ Avoid j a) ∧ (Built i j b ∨ Avoid j b) := by
  cases h with
  | plain g => exact ⟨.inl (.plain g.1),.inl (.plain g.2)⟩
  | box _ q => exact ⟨.inr q.1,.inr q.2⟩
  | app p q => exact ⟨.inl p,.inl q⟩

private theorem Built.inspect (h : Built i j x) (p : Inspect i j x y) :
    Built i j y ∨ Avoid j y := by
  induction p with
  | start => exact .inl h
  | path _ e ih => exact ih.imp (fun a => a.red e) (fun b => b.red e)
  | left _ ih => exact ih.elim (fun q => q.down.1) (fun q => .inr q.1)
  | right _ ih => exact ih.elim (fun q => q.down.2) (fun q => .inr q.2)
  | supply _ l r ih => exact ih.imp (fun q => .app q (.plain l)) (fun q => ⟨q,r⟩)

/-- Every reduct of the prefix retains a maximal call from which i can
be read. Only the prefix must avoid j. Suffix arguments may contain j. -/
theorem cut {tail : List T} (fresh : Avoid j x) (outside : ∀ a ∈ tail, Avoid i a)
    (p : Inspect i j (tail.foldl T.app x) t) (l : Reads i t) (r : Reads j t)
    (e : Red x u) : Visible i u := by
  apply Classical.byContradiction
  intro lost
  have b : Built i j x := .box ⟨_,e,covered_iff.mpr lost⟩ fresh
  have add : ∀ (w : List T), (∀ a ∈ w, Avoid i a) →
      ∀ {v}, Built i j v → Built i j (w.foldl T.app v) := by
    intro w
    induction w with
    | nil => exact fun _ _ g => g
    | cons a w ih =>
      intro f v g
      exact ih (fun z hz => f z (List.mem_cons_of_mem _ hz))
        (.app g (.plain (f a List.mem_cons_self)))
  rcases (add tail outside b).inspect p with g | h
  · exact g.hidden.unread l
  · exact h.unread r

end Reading
