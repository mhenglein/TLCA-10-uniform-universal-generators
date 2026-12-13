import Prune

/-! A deletion on the spine takes precedence over everything in its
    function. An observed slot must be visible through all outer layers. -/
namespace Shield
open WeakCL T

inductive Tick (P : T → Prop) : T → T → Prop
  | k {a b} : P a → P b → Tick P (K ⬝ a ⬝ b) a
  | s {a b c} : P a → P b → P c → Tick P (S ⬝ a ⬝ b ⬝ c) (a ⬝ c ⬝ (b ⬝ c))
  | i {a} : P a → Tick P (I ⬝ a) a
  | drop {x a} : Cut x a → P a → Tick P (x ⬝ a) x
  | left {x y a} : ¬ Cut x a → Tick P x y → Tick P (x ⬝ a) (y ⬝ a)

abbrev Turn := Tick (fun _ => True)
abbrev Skip (b : Nat) := Tick (Small b)
abbrev Turns := Star Turn

inductive Hit (P : T → Prop) : Nat → T → Prop
  | k {k a b} : P a ∨ P b → Hit P k (K ⬝ a ⬝ b)
  | s {k a b c} : P a ∨ P b ∨ P c → Hit P k (S ⬝ a ⬝ b ⬝ c)
  | i {k a} : P a → Hit P k (I ⬝ a)
  | drop {k x a} : Cut x a → P a → Hit P k (x ⬝ a)
  | left {k x a} : ¬ Cut x a → Hit P k x → Hit P (k+1) (x ⬝ a)

inductive Wait (P : T → Prop) : Nat → T → Prop
  | here {x a} : P a → Wait P 0 (x ⬝ a)
  | left {k x a} : ¬ Cut x a → Wait P k x → Wait P (k+1) (x ⬝ a)

def Focus (P : T → Prop) (k : Nat) (x : T) := Hit P k x ∨ Wait P k x

variable {x y z u v a b c : T} {k i n L : Nat} {P Q : T → Prop}

theorem Tick.wave (h : Tick P x y) : Wave P x y := by
  induction h with
  | k p q => exact .k p q
  | s p q r => exact .s p q r
  | i p => exact .i p
  | drop e p => exact .drop e p
  | left _ _ ih => exact .app ih .refl

theorem Tick.head (h : Tick P x y) : Turn x y := by
  induction h with
  | k => exact .k trivial trivial
  | s => exact .s trivial trivial trivial
  | i => exact .i trivial
  | drop e => exact .drop e trivial
  | left e _ ih => exact .left e ih

theorem Tick.active (h : Tick P x y) : ¬ Idle x := by
  induction h with
  | k => exact fun d => d ⟨_,.k⟩
  | s => exact fun d => d ⟨_,.s⟩
  | i => exact fun d => d ⟨_,.i⟩
  | drop e => exact fun d => awake (idleLeft d) e.1.dark
  | left _ _ ih => exact fun d => ih (idleLeft d)

theorem Hit.turn (h : Hit P k x) : ∃ y, Turn x y := by
  induction h with
  | k => exact ⟨_,.k trivial trivial⟩
  | s => exact ⟨_,.s trivial trivial trivial⟩
  | i => exact ⟨_,.i trivial⟩
  | drop e => exact ⟨_,.drop e trivial⟩
  | left e _ ih =>
    obtain ⟨_,q⟩ := ih
    exact ⟨_,.left e q⟩

theorem Hit.active (h : Hit P k x) : ¬ Idle x := h.turn.choose_spec.active

theorem idleK : Idle (K ⬝ a) := by rintro ⟨_,g⟩; cases g with | left e => cases e
theorem idleS : Idle (S ⬝ a ⬝ b) := by
  rintro ⟨_,g⟩; cases g with | left e => cases e with | left d => cases d
theorem idleI : Idle I := by rintro ⟨_,g⟩; cases g

theorem Tick.det (p : Tick P x y) (q : Tick Q x z) : y = z := by
  induction p generalizing z with
  | k =>
    cases q with
    | k => rfl
    | drop t => exact False.elim (notK1 t.1.dark)
    | left _ e => exact False.elim (e.active idleK)
  | s =>
    cases q with
    | s => rfl
    | drop t => exact False.elim (notS2 t.1.dark)
    | left _ e => exact False.elim (e.active idleS)
  | i =>
    cases q with
    | i => rfl
    | drop t => exact False.elim (notI t.1.dark)
    | left _ e => exact False.elim (e.active idleI)
  | drop t =>
    cases q with
    | drop => rfl
    | left d => exact (d t).elim
    | k => exact False.elim (notK1 t.1.dark)
    | s => exact False.elim (notS2 t.1.dark)
    | i => exact False.elim (notI t.1.dark)
  | left d e ih =>
    cases q with
    | left _ u => rw [ih u]
    | drop t => exact (d t).elim
    | k => exact False.elim (e.active idleK)
    | s => exact False.elim (e.active idleS)
    | i => exact False.elim (e.active idleI)

theorem Tick.low {f : Rank} (e : Skip n x y) (s : Safe f n L) (le : L ≤ i) :
    ¬ Hit (f.test i) k x := by
  induction e generalizing k with
  | k p q =>
    intro h
    cases h with
    | k h => exact h.elim (s.low i le p) (s.low i le q)
    | drop d => exact notK1 d.1.dark
    | left _ g => exact g.active idleK
  | s p q r =>
    intro h
    cases h with
    | s h => exact h.elim (s.low i le p) (Or.elim · (s.low i le q) (s.low i le r))
    | drop d => exact notS2 d.1.dark
    | left _ g => exact g.active idleS
  | i p =>
    intro h
    cases h with
    | i h => exact s.low i le p h
    | drop d => exact notI d.1.dark
    | left _ g => exact g.active idleI
  | drop d p =>
    intro h
    cases h with
    | drop _ h => exact s.low i le p h
    | left t => exact t d
    | k => exact notK1 d.1.dark
    | s => exact notS2 d.1.dark
    | i => exact notI d.1.dark
  | left d e ih =>
    intro h
    cases h with
    | drop t => exact d t
    | left _ g => exact ih g
    | k => exact e.active idleK
    | s => exact e.active idleS
    | i => exact e.active idleI

theorem Wait.atK (p : Wait P k (K ⬝ a ⬝ b)) : Hit P k (K ⬝ a ⬝ b) := by
  cases p with
  | here h => exact .k (.inr h)
  | left _ h =>
    cases h with
    | here g => exact .k (.inl g)
    | left _ g => cases g

theorem Wait.atS (p : Wait P k (S ⬝ a ⬝ b ⬝ c)) : Hit P k (S ⬝ a ⬝ b ⬝ c) := by
  cases p with
  | here h => exact .s (.inr (.inr h))
  | left _ h =>
    cases h with
    | here g => exact .s (.inr (.inl g))
    | left _ g =>
      cases g with
      | here t => exact .s (.inl t)
      | left _ t => cases t

theorem Wait.atI (p : Wait P k (I ⬝ a)) : Hit P k (I ⬝ a) := by
  cases p with
  | here h => exact .i h
  | left _ h => cases h

theorem Wait.atCut (p : Wait P k (x ⬝ a)) (h : Cut x a) : Hit P k (x ⬝ a) := by
  cases p with
  | here g => exact .drop h g
  | left d => exact (d h).elim

theorem Wait.hit (p : Wait P k x) (h : Hit Q k x) : Hit P k x := by
  induction h with
  | k => exact p.atK
  | s => exact p.atS
  | i => exact p.atI
  | drop h => exact p.atCut h
  | left d _ ih => cases p with | left _ t => exact .left d (ih t)

theorem Wait.step (p : Wait P k x) (h : Turn x y) (avoid : ¬ Hit P k x) : Wait P k y := by
  induction h generalizing k with
  | k => exact (avoid p.atK).elim
  | s => exact (avoid p.atS).elim
  | i => exact (avoid p.atI).elim
  | drop t => exact (avoid (p.atCut t)).elim
  | left d e ih =>
    cases p with
    | here g => exact .here g
    | left _ t =>
      exact .left (fun g => d ⟨(e.wave.tail (by decide)).mpr g.1,g.2⟩) (ih t fun r => avoid (.left d r))

end Shield
