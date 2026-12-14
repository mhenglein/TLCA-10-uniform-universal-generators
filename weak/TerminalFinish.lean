import TerminalExtract
import TerminalRaw

/-! A decorated reduction is represented by a relation on its two readings.
    P is either unrestricted or one common source bound. -/
namespace Terminal
open WeakCL T

abbrev Walk (p : Plan) := Inert.Path (choices p)
abbrev Along (p : Plan) := Spine (Walk p)

def image (p : Plan) : Nat → T
  | 0 => second p
  | j+1 => .var (j+1)

inductive Dec (p : Plan) (P : T → Prop) : T → T → Prop
  | k : Dec p P K K
  | s : Dec p P S S
  | i : Dec p P I I
  | var (j) : Dec p P (.var j) (image p j)
  | app {x y a b} : Dec p P x y → Dec p P a b → Dec p P (x ⬝ a) (y ⬝ b)
  | frame (s : List Bool) (ρ σ : Nat → T) :
      (∀ i, Dec p P (ρ i) (σ i)) → (∀ i, P (σ i)) →
      Dec p P (sub ρ (raw p s).term) reset

section
variable {p : Plan} {P Q : T → Prop} {x y z a b t u v : T} {s : List Bool}

theorem Dec.mono (h : Dec p P x y) (m : ∀ t, P t → Q t) : Dec p Q x y := by
  induction h with
  | k => exact .k
  | s => exact .s
  | i => exact .i
  | var j => exact .var j
  | app _ _ l r => exact .app l r
  | frame s ρ σ _ hp ih => exact .frame s ρ σ ih (fun i => m _ (hp i))

theorem Dec.plain (p : Plan) (P : T → Prop) (x : T) : ∃ y, Dec p P x y := by
  induction x with
  | K => exact ⟨_,.k⟩
  | S => exact ⟨_,.s⟩
  | I => exact ⟨_,.i⟩
  | var j => exact ⟨_,.var j⟩
  | app _ _ f a =>
    obtain ⟨_,l⟩ := f
    obtain ⟨_,r⟩ := a
    exact ⟨_,.app l r⟩

theorem Dec.pure (p : Plan) (P : T → Prop) (h : x.Closed true) : Dec p P x x := by
  induction x with
  | K => exact .k
  | S => exact .s
  | I => exact .i
  | var => cases h
  | app _ _ f a => exact .app (f h.1) (a h.2)

theorem Dec.template {ρ σ : Nat → T} (h : ∀ i, Dec p P (ρ i) (σ i)) (t : T) :
    Dec p P (sub ρ t) (sub σ t) := by
  induction t with
  | K => exact .k
  | S => exact .s
  | I => exact .i
  | var j => exact h j
  | app _ _ f a => exact .app f a

theorem walkApp (l : Walk p x y) (r : Walk p a b) : Walk p (x ⬝ a) (y ⬝ b) :=
  (l.map (· ⬝ a) (fun e => Inert.Step.left e)).trans
    (r.map (y ⬝ ·) (fun e => Inert.Step.right e))

theorem alongWalk (h : Along p x y) : Walk p x y := by
  induction h with
  | app _ r ih => exact walkApp ih r
  | _ => exact .refl

end

inductive Inside (u : T) : T → Prop
  | here : Inside u u
  | left {x y} : Inside u x → Inside u (x ⬝ y)
  | right {x y} : Inside u y → Inside u (x ⬝ y)

def Proper (u : T) : T → Prop
  | x ⬝ y => Inside u x ∨ Inside u y
  | _ => False

/-- Projected exits at a premature stop may ignore almost every input. -/
inductive Return (p : Plan) (P : T → Prop) : T → T → Prop
  | none {t} : Return p P reset t
  | one {b t} : Return p P (reset ⬝ b) t
  | both {b c d u t} : Dec p P c d → Walk p c u → Proper u t →
      Return p P (reset ⬝ b ⬝ d) t

/-- Expanding the frame permits ordinary reduction of the projected template
    to the actual split, read with all its nested records still decorated. -/
inductive Cut (p : Plan) (P : T → Prop) : T → T → Prop
  | app {x y a b u v z} : Red z (y ⬝ b) → Dec p P x y → Dec p P a b →
      Walk p x u → Walk p a v → Cut p P z (u ⬝ v)

def Visible (p : Plan) (s : List Bool) (t : T) :=
  ∃ u, Inside u t ∧ (Shows p s u ∨ Shows p (true :: s) u)

def Expanded (p : Plan) (P : T → Prop) (s : List Bool) (t : T) :=
  ∃ (σ : Nat → T) (a b : T), (∀ i, P (σ i)) ∧ P a ∧ P b ∧
    (Cut p P (sub σ (raw p s).term) t ∨
     Cut p P (sub σ (raw p s).term ⬝ a) t ∨
     Cut p P (sub σ (raw p s).term ⬝ a ⬝ b) t)

/-- x,y are the readings at the last instruction boundary and t is the
    required result. Applications add untouched exterior arguments. -/
inductive Finish (p : Plan) (P : T → Prop) : T → T → T → Prop
  | k : Finish p P K K K
  | s : Finish p P S S S
  | i : Finish p P I I I
  | var (j) : Finish p P (.var j) (image p j) (.var j)
  | app {x y a b t u} : Finish p P x y t → Dec p P a b → Walk p a u →
      Finish p P (x ⬝ a) (y ⬝ b) (t ⬝ u)
  | stop {x y t s} : Dec p P x y → Walk p x t → Return p P y t →
      Visible p s t → Expanded p P s t → Finish p P x y t

variable {p : Plan} {P : T → Prop} {x y t : T}

theorem Finish.info (h : Finish p P x y t) : Dec p P x y ∧ Walk p x t := by
  induction h with
  | k => exact ⟨.k,.refl⟩
  | s => exact ⟨.s,.refl⟩
  | i => exact ⟨.i,.refl⟩
  | var j => exact ⟨.var j,.refl⟩
  | app _ h q ih => exact ⟨.app ih.1 h,walkApp ih.2 q⟩
  | stop d w => exact ⟨d,w⟩

/-- Each spine argument has P. -/
def Slots (P : T → Prop) : T → Prop
  | x ⬝ y => Slots P x ∧ P y
  | _ => True

def Allowed (p : Plan) (P : T → Prop) (y t : T) :=
  ∀ ⦃x' y'⦄, Red y y' → Dec p P x' y' → Walk p x' t → Slots P y'

/-- The conclusion for head execution. P is fixed before the run. -/
def Simulation (p : Plan) :=
  ∀ (P : T → Prop), P K → ∀ ⦃x y t⦄, Dec p P x y → Walk p x t →
    Allowed p P y t → ∃ a b, Red y b ∧ Finish p P a b t

end Terminal
