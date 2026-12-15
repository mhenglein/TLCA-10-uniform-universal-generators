/-! Finite primitive recursive expressions. Arguments are applied from
    left to right. Slot 0 is the final argument, as in Presentation.applyAll. -/
namespace Terminal

inductive Prim : Nat → Type where
  | zero {n} : Prim n
  | succ : Prim 1
  | proj {n} : Fin n → Prim n
  | comp {n k} : Prim k → (Fin k → Prim n) → Prim n
  | prec {n} : Prim n → Prim (n+2) → Prim (n+1)

namespace Prim

variable {n k : Nat}

abbrev Args (n : Nat) := Fin n → Nat

def snoc {α : Type} (xs : Fin n → α) (x : α) : Fin (n+1) → α :=
  Fin.cases x xs

def prev {α : Type} (xs : Fin (n+1) → α) : Fin n → α := fun i => xs i.succ

@[simp] theorem last_snoc {α : Type} (xs : Fin n → α) (x : α) : snoc xs x 0 = x := rfl

@[simp] theorem prev_snoc {α : Type} (xs : Fin n → α) (x : α) :
    prev (snoc xs x) = xs := rfl

theorem snoc_prev {α : Type} (xs : Fin (n+1) → α) : snoc (prev xs) (xs 0) = xs := by
  funext i
  cases i using Fin.cases <;> rfl

def recValue (base : Nat) (step : Nat → Nat → Nat) : Nat → Nat
  | 0 => base
  | i+1 => step i (recValue base step i)

def run : {n : Nat} → Prim n → Args n → Nat
  | _, .zero, _ => 0
  | _, .succ, xs => xs 0 + 1
  | _, .proj i, xs => xs i
  | _, .comp f gs, xs => f.run (fun i => (gs i).run xs)
  | _, .prec b s, xs =>
      recValue (b.run (prev xs)) (fun i y => s.run (snoc (snoc (prev xs) i) y)) (xs 0)

@[simp] theorem run_zero (xs : Args n) : zero.run xs = 0 := rfl
@[simp] theorem run_proj (xs : Args n) (i : Fin n) : (proj i).run xs = xs i := rfl

theorem prec_zero (b : Prim n) (s : Prim (n+2)) (xs : Args n) :
    (prec b s).run (snoc xs 0) = b.run xs := rfl

theorem prec_succ (b : Prim n) (s : Prim (n+2)) (xs : Args n) (i : Nat) :
    (prec b s).run (snoc xs (i+1)) =
      s.run (snoc (snoc xs i) ((prec b s).run (snoc xs i))) := rfl

end Prim
end Terminal
