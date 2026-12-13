import Gate

/-! Compile finite-control two-stack machines into weak SKI. This file
    defines the machine model, tags, literal stack values and dispatcher. -/
namespace Presentation.Choice.Machine
open WeakCL T Four

/-- 0,1,2,3 encode K,S,I,application. The fifth symbol is available as a blank. -/
abbrev Digit := Fin 5
abbrev Word := List Digit

def word : T → Word
  | K => [0]
  | S => [1]
  | I => [2]
  | .app a b => 3 :: (word a ++ word b)
  | .var _ => []

inductive Cmd (n : Nat) where
  | halt (b : Bool)
  | swap (j : Fin n)
  | push (a : Digit) (j : Fin n)
  | pop (empty : Fin n) (next : Digit → Fin n)

abbrev Program (n : Nat) := Fin n → Cmd n

variable {n m : Nat}

/-- Only finite runs returning a bit are needed. Pop and push use the
    second stack. Swapping gives access to the first. -/
inductive Run (p : Program n) : Fin n → Word → Word → Bool → Prop where
  | halt {i l r b} : p i = .halt b → Run p i l r b
  | swap {i j l r b} : p i = .swap j → Run p j r l b → Run p i l r b
  | push {i j a l r b} : p i = .push a j → Run p j l (a::r) b → Run p i l r b
  | nil {i j l b next} : p i = .pop j next → Run p j l [] b → Run p i l [] b
  | cons {i j a l r b next} : p i = .pop j next → Run p (next a) l r b → Run p i l (a::r) b

abbrev E (m : Nat) := Expr (Fin m ⊕ Empty)
def v (j : Fin m) : E m := .slot (.inl j)
def lam (t : E m) := eval Empty.elim (abstractVec m t)

/- The purity argument in Closing, specialized here to no free slots. -/
def pureE {α : Type} : Expr α → Prop
  | .lit t => t.Closed true
  | .slot _ => True
  | .app f x => pureE f ∧ pureE x

private theorem bind_pure (t : E (m+1)) (h : pureE t) : pureE (bindOne t) := by
  induction t with
  | lit => exact ⟨trivial,h⟩
  | slot x =>
    cases x with
    | inr i => cases i
    | inl i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ => exact ⟨trivial,trivial⟩
  | app _ _ f g => exact ⟨⟨trivial,f h.1⟩,g h.2⟩

theorem lam_closed (t : E m) (h : pureE t) : (lam t).Closed true := by
  induction m with
  | succ m ih => exact ih _ (bind_pure t h)
  | zero =>
    change (eval Empty.elim (clearFin t)).Closed true
    induction t with
    | lit => exact h
    | slot x => cases x with | inr i => cases i | inl i => exact Fin.elim0 i
    | app _ _ f g => exact ⟨f h.1,g h.2⟩

theorem fire (e : E m) (xs : Fin m → T) :
    Red (applyAll T.app (lam e) xs) (eval (Sum.elim xs Empty.elim) e) :=
  betaVec e xs Empty.elim

def x2 (s t : T) : Fin 2 → T := Fin.cases t (fun _ => s)
def x3 (s t u : T) : Fin 3 → T := Fin.cases u (x2 s t)
def x4 (s t u w : T) : Fin 4 → T := Fin.cases w (x3 s t u)

def tag (j : Fin m) := lam (v j)
theorem tag_closed (j : Fin m) : (tag j).Closed true := lam_closed _ trivial

def feed : {m : Nat} → (Fin m → T) → T
  | 0, _ => I
  | _+1, f => extra (feed (fun j => f j.succ)) (f 0)

theorem feed_closed (f : Fin m → T) (c : ∀ j, (f j).Closed true) : (feed f).Closed true := by
  induction m with
  | zero => rfl
  | succ m ih => exact extra_closed (ih _ (fun j => c j.succ)) (c 0)

theorem feed_apply (f : Fin m → T) (x : T) :
    Red (feed f ⬝ x) (applyAll T.app x f) := by
  induction m with
  | zero => exact .single (.i rfl)
  | succ m ih => exact (extra_red _ _ _).trans ((ih _).left _)

theorem lookup (f : Fin m → T) (j : Fin m) : Red (feed f ⬝ tag j) (f j) :=
  (feed_apply f (tag j)).trans (fire (v j) f)

def nil := lam (m := 2) (v 1)
def cons := lam (m := 4) (v 0 ◆ v 3 ◆ v 2)

def pack : Word → T
  | [] => nil
  | a::r => cons ⬝ tag a ⬝ pack r

theorem pack_closed (w : Word) : (pack w).Closed true := by
  induction w with
  | nil => exact lam_closed _ trivial
  | cons a r ih => exact ⟨⟨lam_closed _ ⟨⟨trivial,trivial⟩,trivial⟩,tag_closed a⟩,ih⟩

theorem empty_case (u f : T) : Red (pack [] ⬝ u ⬝ f) u :=
  fire (v 1) (x2 u f)

theorem cons_case (u f : T) (a : Digit) (r : Word) :
    Red (pack (a::r) ⬝ u ⬝ f) (f ⬝ tag a ⬝ pack r) :=
  fire (v 0 ◆ v 3 ◆ v 2) (x4 (tag a) (pack r) u f)

def quoteWord (t : T) := pack (word t)

end Presentation.Choice.Machine
