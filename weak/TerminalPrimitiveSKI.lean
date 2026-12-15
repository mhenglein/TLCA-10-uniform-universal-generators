import TerminalPrimitive
import TerminalMonitor

/-! Bracket compilation of primitive recursive expressions on unary Scott
    numerals. Each result is an ordinary finite forward reduction. -/
namespace Terminal.Prim
open WeakCL T Presentation Presentation.Choice
open Machine (E v lam fire lam_closed pureE tag x2 x3 x4)

variable {n k : Nat}

/- The recursion combinator. With b and s already applied to the
   parameters, R R b s returns b at zero and s i (R R b s i) at i+1.
   The digit tag in the successor continuation is ignored. -/
private def next : E 5 :=
  v 0 ◆ v 3 ◆ (v 2 ◆ v 2 ◆ v 1 ◆ v 0 ◆ v 3)

private def body : E 4 :=
  v 0 ◆ (.lit K ◆ (.lit K ◆ (.lit K ◆ v 2))) ◆ .lit (lam next) ◆ v 3 ◆ v 2 ◆ v 1

private def recurse := lam body ⬝ lam body

private theorem recurse_closed : recurse.Closed true := by
  have c := lam_closed next
    ⟨⟨trivial,trivial⟩,⟨⟨⟨trivial,trivial⟩,trivial⟩,trivial⟩,trivial⟩
  have d := lam_closed body
    ⟨⟨⟨⟨⟨trivial,trivial,trivial,trivial,trivial⟩,c⟩,trivial⟩,trivial⟩,trivial⟩
  exact ⟨d,d⟩

private theorem recurse_run {b s : T} {B : Nat} {g : Nat → Nat → Nat}
    (hb : Red b (num B))
    (hs : ∀ i j, Red (s ⬝ num i ⬝ num j) (num (g i j))) (n : Nat) :
    Red (recurse ⬝ b ⬝ s ⬝ num n) (num (recValue B g n)) := by
  let R := lam body
  let z := K ⬝ (K ⬝ (K ⬝ b))
  have step (a : Nat) :
      Red (recurse ⬝ b ⬝ s ⬝ num a) (num a ⬝ z ⬝ lam next ⬝ R ⬝ b ⬝ s) :=
    fire body (x4 R b s (num a))
  induction n with
  | zero =>
    apply (step 0).trans
    apply ((((Machine.empty_case z (lam next)).left R).left b).left s).trans
    exact .cons (.left (.left .k)) (.cons (.left .k) (.cons .k hb))
  | succ i ih =>
    apply (step (i+1)).trans
    rw [← next_num]
    apply ((((Machine.cons_case z (lam next) 0 (List.replicate i 0)).left R).left b).left s).trans
    let xs : Fin 5 → T := Fin.cases s (x4 (tag (0 : Machine.Digit)) (num i) R b)
    apply (fire next xs).trans
    exact (ih.right (s ⬝ num i)).trans (hs i _)

/-- Unreduced calls in a bracket, with the arguments in slot order. -/
private def apps (t : E n) (ys : Fin k → E n) := applyAll Expr.app t ys

private theorem apps_pure {t : E n} {ys : Fin k → E n}
    (ht : pureE t) (hy : ∀ i, pureE (ys i)) : pureE (apps t ys) := by
  induction k with
  | zero => exact ht
  | succ k ih => exact ⟨ih (ys := fun i => ys i.succ) (fun i => hy _),hy 0⟩

private theorem apps_eval (t : E n) (ys : Fin k → E n) (xs : Fin n → T) :
    eval (Sum.elim xs Empty.elim) (apps t ys) =
      applyAll T.app (eval (Sum.elim xs Empty.elim) t)
        (fun i => eval (Sum.elim xs Empty.elim) (ys i)) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (· ⬝ _) (ih (fun i => ys i.succ))

private def substitute (f : T) (gs : Fin k → T) : E n :=
  apps (.lit f) (fun i => apps (.lit (gs i)) v)

private def recursion (b s : T) : E (n+1) :=
  .lit recurse ◆ apps (.lit b) (fun i : Fin n => v i.succ)
    ◆ apps (.lit s) (fun i : Fin n => v i.succ) ◆ v 0

def code : {n : Nat} → Prim n → T
  | n, .zero => lam (m := n) (.lit (num 0))
  | _, .succ => push
  | _, .proj i => lam (v i)
  | n, .comp f gs => lam (m := n) (substitute f.code (fun i => (gs i).code))
  | _, @Prim.prec n b s => lam (recursion (n := n) b.code s.code)

theorem code_closed (f : Prim n) : f.code.Closed true := by
  induction f with
  | zero => exact lam_closed _ (num_closed 0)
  | succ => exact push_closed
  | proj => exact lam_closed _ trivial
  | comp f gs hf hg =>
    rw [code]
    apply lam_closed
    exact apps_pure hf (fun i => apps_pure (hg i) (fun _ => trivial))
  | prec b s hb hs =>
    rw [code]
    apply lam_closed
    exact ⟨⟨⟨recurse_closed,apps_pure hb (fun _ => trivial)⟩,
        apps_pure hs (fun _ => trivial)⟩,trivial⟩

def call (t : T) (xs : Args n) := applyAll T.app t (fun i => num (xs i))

private theorem call_snoc (t : T) (xs : Args n) (x : Nat) :
    call t (snoc xs x) = call t xs ⬝ num x := rfl

/-- Reduce each operand separately. No evaluation order is imposed. -/
theorem arguments (t : T) {xs ys : Fin n → T} (h : ∀ i, Red (xs i) (ys i)) :
    Red (applyAll T.app t xs) (applyAll T.app t ys) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    have r := ih (xs := fun i => xs i.succ) (ys := fun i => ys i.succ) (fun i => h _)
    exact (r.left _).trans ((h 0).right _)

theorem code_run (f : Prim n) (xs : Args n) :
    Red (call f.code xs) (num (f.run xs)) := by
  induction f with
  | @zero n => exact fire (.lit (num 0)) (fun i => num (xs i))
  | succ =>
    change Red (push ⬝ num (xs 0)) (num (xs 0 + 1))
    rw [next_num]
    exact .refl
  | proj i => exact fire (v i) (fun j => num (xs j))
  | @comp n k f gs hf hg =>
    rw [code,run]
    apply (fire (substitute f.code (fun i => (gs i).code)) (fun i => num (xs i))).trans
    simp only [substitute,apps_eval]
    exact (arguments f.code (xs := fun i => call (gs i).code xs)
      (ys := fun i => num ((gs i).run xs)) (fun i => hg i xs)).trans (hf _)
  | @prec n b s hb hs =>
    rw [code,run]
    apply (fire (recursion b.code s.code) (fun i => num (xs i))).trans
    simp only [recursion,eval,apps_eval]
    have step (i y : Nat) :
        Red (call s.code (prev xs) ⬝ num i ⬝ num y)
          (num (s.run (snoc (snoc (prev xs) i) y))) := by
      rw [← call_snoc,← call_snoc]
      exact hs _
    exact recurse_run (hb (prev xs)) step (xs 0)

end Terminal.Prim
