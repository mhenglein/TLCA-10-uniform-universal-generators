import HeadBound

/-!
Free readings in weak SKI. The observer can append an inert name different
from the target and select one argument at a variable head. There is no
primitive selection in this relation. Positions are variable names.
-/
namespace Reading
open WeakCL T

def tip : T → T
  | f ⬝ _ => tip f
  | t => t

def Call (x : T) := ∃ k, tip x = .var k

inductive Operand (a : T) : T → Prop where
  | last {x} : Operand a (x ⬝ a)
  | prev {x b} : Operand a x → Operand a (x ⬝ b)

/-- Selecting at the target head is redundant since that head already wins. -/
inductive Reads (i : Nat) : T → Prop where
  | hit {x} : tip x = .var i → Reads i x
  | path {x y} : Red x y → Reads i y → Reads i x
  | supply {x j} : j ≠ i → Reads i (x ⬝ .var j) → Reads i x
  | select {x a} : Call x → Operand a x → Reads i a → Reads i x

def Avoid (i : Nat) : T → Prop
  | .var k => k ≠ i
  | x ⬝ y => Avoid i x ∧ Avoid i y
  | _ => True

variable {x y z a b t u : T} {i j k : Nat}

theorem Avoid.step (h : Avoid i x) (e : Step true x y) : Avoid i y := by
  induction e with
  | k => exact h.1.2
  | s => exact ⟨⟨h.1.1.2,h.2⟩,h.1.2,h.2⟩
  | i => exact h.2
  | left _ ih => exact ⟨ih h.1,h.2⟩
  | right _ ih => exact ⟨h.1,ih h.2⟩

theorem Avoid.red (h : Avoid i x) (p : Red x y) : Avoid i y := by
  induction p with
  | refl => exact h
  | cons e _ ih => exact ih (h.step e)

theorem Avoid.operand (h : Avoid i x) (u : Operand a x) : Avoid i a := by
  induction u with
  | last => exact h.2
  | prev _ ih => exact ih h.1

theorem Avoid.tip_ne (h : Avoid i x) : tip x ≠ .var i := by
  induction x with
  | app _ _ ih _ => exact ih h.1
  | var => intro e; cases e; exact h rfl
  | _ => intro e; cases e

theorem Avoid.unread (h : Avoid i x) (p : Reads i x) : False := by
  induction p with
  | hit e => exact h.tip_ne e
  | path r _ ih => exact ih (h.red r)
  | supply ne _ ih => exact ih ⟨h,ne⟩
  | select _ g _ ih => exact ih (h.operand g)

theorem spineOfIdle (h : ¬ ∃ y, Head x y) (e : Red x y) : Spine Red x y := by
  obtain ⟨_,r,f⟩ := Presentation.HeadBound.project e
  cases r with
  | refl => exact f
  | cons g => exact (h ⟨_,g⟩).elim

theorem Call.idle (h : Call x) : ¬ ∃ y, Head x y := by
  rintro ⟨_,e⟩
  induction e with
  | left _ ih => exact ih h
  | _ => obtain ⟨_,eq⟩ := h; cases eq

theorem sameTip (p : Spine Red x y) : tip x = tip y := by
  induction p with
  | app _ _ ih => exact ih
  | _ => rfl

theorem Call.red (h : Call x) (p : Red x y) : Call y := by
  obtain ⟨k,e⟩ := h
  exact ⟨k,(sameTip (spineOfIdle (Call.idle ⟨k,e⟩) p)).symm.trans e⟩

theorem Operand.along (h : Operand a x) (p : Spine Red x y) :
    ∃ b, Operand b y ∧ Red a b := by
  induction h generalizing y with
  | last => cases p with | app _ e => exact ⟨_,.last,e⟩
  | prev _ ih =>
    cases p with
    | app q =>
      obtain ⟨_,h,e⟩ := ih q
      exact ⟨_,.prev h,e⟩

/-- Persistence is for free readings only. A paid inspection can be erased. -/
theorem Reads.red (p : Reads i x) (r : Red x y) : Reads i y := by
  induction p generalizing y with
  | hit e => exact .hit ((sameTip (spineOfIdle (Call.idle ⟨_,e⟩) r)).symm.trans e)
  | path g _ ih =>
    obtain ⟨_,l,k⟩ := g.join r
    exact .path k (ih l)
  | supply ne _ ih => exact .supply ne (ih (r.left _))
  | select f a _ ih =>
    obtain ⟨_,g,h⟩ := a.along (spineOfIdle f.idle r)
    exact .select (f.red r) g (ih h)

end Reading
