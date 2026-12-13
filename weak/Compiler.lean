import WeakCL.Syntax

/-! A finite deterministic presentation and its literal weak SKI simulation.
    Parameter 0 is the last argument. Calls in a rule body can be recursive. -/
namespace Presentation
open WeakCL T

inductive Tree (n : Nat) (α : Type) where
  | sym (j : Fin n)
  | param (x : α)
  | app (p q : Tree n α)

abbrev Term (n : Nat) := Tree n Nat
scoped infixl:70 " ◇ " => Tree.app

structure Rules (n : Nat) where
  arity : Fin n → Nat
  rhs : (j : Fin n) → Tree n (Fin (arity j))

variable {n m : Nat} {α β : Type}

def Tree.Closed : Term n → Prop
  | .sym _ => True
  | .param _ => False
  | .app p q => p.Closed ∧ q.Closed

def subst (xs : α → Term n) : Tree n α → Term n
  | .sym j => .sym j
  | .param x => xs x
  | .app p q => subst xs p ◇ subst xs q

/-- Left-associated application, with the last argument indexed by 0. -/
def applyAll (op : α → α → α) : {m : Nat} → α → (Fin m → α) → α
  | 0, f, _ => f
  | _+1, f, xs => op (applyAll op f (fun j => xs j.succ)) (xs 0)

inductive Step (R : Rules n) : Term n → Term n → Prop
  | fire (j : Fin n) (xs : Fin (R.arity j) → Term n) :
      Step R (applyAll Tree.app (.sym j) xs) (subst xs (R.rhs j))
  | left {a b c : Term n} : Step R a b → Step R (a ◇ c) (b ◇ c)
  | right {a b c : Term n} : Step R a b → Step R (c ◇ a) (c ◇ b)

abbrev Path (R : Rules n) := Star (Step R)

/-- Auxiliary expressions with SKI constants and a finite collection of
    formal slots. No rule of the presentation appears in the target. -/
inductive Expr (α : Type) where
  | lit (c : T)
  | slot (x : α)
  | app (p q : Expr α)
scoped infixl:70 " ◆ " => Expr.app

def eval (ρ : α → T) : Expr α → T
  | .lit c => c
  | .slot x => ρ x
  | .app p q => eval ρ p ⬝ eval ρ q

def bindOne : Expr (Fin (m+1) ⊕ α) → Expr (Fin m ⊕ α)
  | .lit c => .lit K ◆ .lit c
  | .slot (.inr x) => .lit K ◆ .slot (.inr x)
  | .slot (.inl i) => Fin.cases (.lit I) (fun j => .lit K ◆ .slot (.inl j)) i
  | .app p q => .lit S ◆ bindOne p ◆ bindOne q

theorem beta (t : Expr (Fin (m+1) ⊕ α)) (xs : Fin (m+1) → T) (ρ : α → T) :
    Red (eval (Sum.elim (fun i : Fin m => xs i.succ) ρ) (bindOne t) ⬝ xs 0)
      (eval (Sum.elim xs ρ) t) := by
  induction t with
  | lit => exact .single .k
  | slot x =>
    cases x with
    | inr => exact .single .k
    | inl j =>
      cases j using Fin.cases with
      | zero => exact .single (.i rfl)
      | succ => exact .single .k
  | app _ _ h g => exact .cons .s (h.app g)

def clearFin : Expr (Fin 0 ⊕ α) → Expr α
  | .lit c => .lit c
  | .slot (.inl i) => Fin.elim0 i
  | .slot (.inr x) => .slot x
  | .app p q => clearFin p ◆ clearFin q

def abstractVec : (m : Nat) → Expr (Fin m ⊕ α) → Expr α
  | 0, t => clearFin t
  | m+1, t => abstractVec m (bindOne t)

theorem betaVec (t : Expr (Fin m ⊕ α)) (xs : Fin m → T) (ρ : α → T) :
    Red (applyAll T.app (eval ρ (abstractVec m t)) xs) (eval (Sum.elim xs ρ) t) := by
  induction m with
  | zero =>
    suffices eval ρ (clearFin t) = eval (Sum.elim xs ρ) t from by
      change Red (eval ρ (clearFin t)) _
      rw [this]
      exact .refl
    induction t with
    | lit => rfl
    | slot a => cases a with | inl i => exact Fin.elim0 i | inr => rfl
    | app _ _ h g => simp only [clearFin, eval, h, g]
  | succ m ih =>
    exact ((ih (bindOne t) (fun j => xs j.succ)).left (xs 0)).trans (beta t xs ρ)

theorem mapAll (g : α → β) (op : α → α → α) (op' : β → β → β)
    (h : ∀ x y, g (op x y) = op' (g x) (g y))
    (f : α) (xs : Fin m → α) :
    g (applyAll op f xs) = applyAll op' (g f) (fun j => g (xs j)) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [applyAll, h, ih, applyAll]

theorem redAll {p q : T} (h : Red p q) (xs : Fin m → T) :
    Red (applyAll T.app p xs) (applyAll T.app q xs) := by
  induction m with
  | zero => exact h
  | succ m ih => exact (ih (fun j => xs j.succ)).left _

/- An ordinary abstraction may erase data too early to separate partial
   applications. Wrap the first two arguments of each arity ≥ 2 head.
   Before any arguments the tag is S. After a it is K a. -/
def hold (f tag : T) := S ⬝ (S ⬝ (K ⬝ K) ⬝ f) ⬝ tag

def save (f : T) := S ⬝ (S ⬝ (K ⬝ S) ⬝ (S ⬝ (K ⬝ (S ⬝ (K ⬝ K))) ⬝ f)) ⬝ K

def protect (m : Nat) (f : T) := if 2 ≤ m then hold (save f) S else f

def protectExpr (m : Nat) (f : Expr α) : Expr α :=
  if 2 ≤ m then
    let h := S ⬝ (K ⬝ K)
    let s := .lit S ◆ (.lit (S ⬝ (K ⬝ S)) ◆ (.lit (S ⬝ (K ⬝ h)) ◆ f)) ◆ .lit K
    .lit S ◆ (.lit h ◆ s) ◆ .lit S
  else f

theorem evalProtect (m : Nat) (ρ : α → T) (f : Expr α) :
    eval ρ (protectExpr m f) = protect m (eval ρ f) := by
  unfold protectExpr protect
  split <;> rfl

theorem holdStep (f tag a : T) : Red (hold f tag ⬝ a) (f ⬝ a) := by
  exact .cons .s (.cons (.left .s) (.cons (.left (.left .k)) (.single .k)))

theorem saveStep (f a : T) : Red (save f ⬝ a) (hold (f ⬝ a) (K ⬝ a)) := by
  exact .cons .s (.cons (.left .s) (.cons (.left (.left .k))
    (.cons (.left (.right .s)) (.single (.left (.right (.left .k)))))))

theorem protectStep (m : Nat) (h : 2 ≤ m) (f a : T) :
    Red (protect m f ⬝ a) (hold (f ⬝ a) (K ⬝ a)) := by
  rw [protect, ite_eq_left h]
  exact (holdStep ..).trans (saveStep ..)

theorem protectAll (f : T) (xs : Fin m → T) :
    Red (applyAll T.app (protect m f) xs) (applyAll T.app f xs) := by
  match m with
  | 0 => exact .refl
  | 1 => exact .refl
  | m+2 =>
    induction m with
    | zero =>
      exact ((protectStep 2 (by decide) f (xs (Fin.succ 0))).left (xs 0)).trans (holdStep ..)
    | succ m ih =>
      change Red (applyAll T.app (protect (m+2) f) (fun j : Fin (m+2) => xs j.succ) ⬝ xs 0) _
      exact (ih (fun j => xs j.succ)).left _

/-- The rule body is open in its parameters and in the vector of code
    components. Every reference j calls component j with that same vector. -/
abbrev Slots (m n : Nat) := Fin m ⊕ (Fin n ⊕ Empty)

def template : Tree n (Fin m) → Expr (Slots m n)
  | .sym j =>
    let code := fun i : Fin n => Expr.slot (α := Slots m n) (.inr (.inl i))
    applyAll Expr.app (code j) code
  | .param x => .slot (.inl x)
  | .app p q => template p ◆ template q

def code (R : Rules n) (j : Fin n) : T :=
  let f := abstractVec (R.arity j) (template (R.rhs j))
  eval Empty.elim (abstractVec n (protectExpr (R.arity j) f))

def image (R : Rules n) (j : Fin n) : T :=
  applyAll T.app (code R j) (code R)

def translate (R : Rules n) : Term n → T
  | .sym j => image R j
  | .param x => .var x
  | .app p q => translate R p ⬝ translate R q

def env (R : Rules n) : Fin n ⊕ Empty → T := Sum.elim (code R) Empty.elim

def body (R : Rules n) (j : Fin n) : T :=
  eval (env R) (abstractVec (R.arity j) (template (R.rhs j)))

theorem unfoldHead (R : Rules n) (j : Fin n) :
    Red (image R j) (protect (R.arity j) (body R j)) := by
  unfold body
  rw [← evalProtect]
  exact betaVec _ (code R) Empty.elim

theorem evalTemplate (R : Rules n) (t : Tree n (Fin m)) (xs : Fin m → Term n) :
    eval (Sum.elim (fun i => translate R (xs i)) (env R)) (template t) =
      translate R (subst xs t) := by
  induction t with
  | sym j =>
    unfold template
    rw [mapAll (eval _) Expr.app T.app (fun _ _ => rfl)]
    rfl
  | param => rfl
  | app _ _ h g => simp only [template, eval, subst, translate, h, g]

theorem fireSim (R : Rules n) (j : Fin n) (xs : Fin (R.arity j) → Term n) :
    Red (translate R (applyAll Tree.app (.sym j) xs)) (translate R (subst xs (R.rhs j))) := by
  rw [mapAll (translate R) Tree.app T.app (fun _ _ => rfl), ← evalTemplate]
  let args := fun i => translate R (xs i)
  exact (redAll (unfoldHead R j) args).trans
    ((protectAll (body R j) args).trans (betaVec _ args (env R)))

theorem simulate {R : Rules n} {p q : Term n} (h : Path R p q) :
    Red (translate R p) (translate R q) := by
  induction h with
  | refl => exact .refl
  | cons e tail ih =>
    refine Star.trans ?_ ih
    clear ih tail
    induction e with
    | fire j xs => exact fireSim R j xs
    | left _ l => exact Steps.left l _
    | right _ r => exact Steps.right r _

end Presentation
