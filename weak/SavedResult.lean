import SavedWalk
import Filtered

/-! A response at any positive arity supplies a reset word. The same
    halting test works with each of I, K, S as the live branch. -/
namespace Presentation.Choice.Saved
open WeakCL T Four Machine Splice
open Register (B reset)
open Filtered (fill fillRed fillClosed)

variable {a x e : T} {l : List T} {n : Nat}

theorem resetList (args : List T) : Red (args.foldl T.app B) B := by
  induction args with
  | nil => exact .refl
  | cons v xs ih => exact (Silent.liftArgs (reset v) xs).trans ih

theorem atResponse (c : a.Closed true) (j i : Nat) (ns : List Nat) (args : List T)
    (h : Red ((ns.map T.var).foldl T.app (a ⬝ .var i)) (args.foldl T.app (.var j)))
    (one : Bool) :
    (Admits (gate (selector a (program a))) one ∧
      ¬ Carrier.Passes (gate (selector a (program a)))) ∧
    (Admits (Unary.system (selector a (program a))) one ∧
      ¬ Carrier.Passes (Unary.system (selector a (program a)))) := by
  have applyFill (xs : List T) (u : T) :
      fill B (xs.foldl T.app u) = (xs.map (fill B)).foldl T.app (fill B u) := by
    induction xs generalizing u with
    | nil => rfl
    | cons z ys ih => exact ih (u ⬝ z)
  have path := fillRed B h
  rw [applyFill,applyFill] at path
  simp only [fill,fillClosed _ c] at path
  exact separation c (x := B) (l := (ns.map T.var).map (fill B))
    (path.trans (resetList _)) one

theorem excluded (c : a.Closed true) (d : e.Closed true) (g : Shield.Dark e) (one : Bool) :
    ¬ Admits (gate (selector a e)) one :=
  Mixed.reject (pure c d) (g.pre (stored a e)) one

def guardedProgram (a : T) (prog : Program n) (j : Fin n) (l r : Word) :=
  selector a (parameter prog j l r ⬝ program a)

theorem machine (c : a.Closed true) (w : Red (l.foldl T.app (a ⬝ x)) B)
    (prog : Program n) (j : Fin n) (u v : Word) (one : Bool) :
    (Admits (gate (guardedProgram a prog j u v)) one ↔ Halts prog j u v) ∧
    (Admits (Unary.system (guardedProgram a prog j u v)) one ↔ Halts prog j u v) := by
  have pos (h : Halts prog j u v) :=
    generates c (((success h).left (program a)).trans (.single (.i rfl))) w one
  have neg (h : Admits (gate (guardedProgram a prog j u v)) one) : Halts prog j u v :=
    Classical.byContradiction fun g => excluded c (e := parameter prog j u v ⬝ program a)
      ⟨parameter_closed ..,closed c⟩ ((failure g).app _) one h
  exact ⟨⟨neg,fun h => Unary.included (pos h)⟩,⟨fun h => neg (Unary.included h),pos⟩⟩

theorem machineOutside (c : a.Closed true) (prog : Program n) (j : Fin n) (u v : Word) :
    ¬ Carrier.Passes (gate (guardedProgram a prog j u v)) ∧
    ¬ Carrier.Passes (Unary.system (guardedProgram a prog j u v)) := by
  have d : (parameter prog j u v ⬝ program a).Closed true :=
    ⟨parameter_closed ..,closed c⟩
  by_cases g : Halts prog j u v
  · exact outside c d (((success g).left _).trans (.single (.i rfl)))
  · have no := excluded c d ((failure g).app _) true
    exact ⟨fun h => no (Carrier.generates (ordinaryGate _) h true),
      fun h => no (Unary.included (Carrier.generates (ordinaryUnary _) h true))⟩

theorem allLetters (m : a ∈ [I,K,S]) (prog : Program n) (j : Fin n) (u v : Word)
    (one : Bool) :
    (Admits (gate (guardedProgram a prog j u v)) one ↔ Halts prog j u v) ∧
    (Admits (Unary.system (guardedProgram a prog j u v)) one ↔ Halts prog j u v) ∧
    ¬ Carrier.Passes (gate (guardedProgram a prog j u v)) ∧
    ¬ Carrier.Passes (Unary.system (guardedProgram a prog j u v)) := by
  have tests := machine (letters m).1 (letters m).2 prog j u v one
  exact ⟨tests.1,tests.2,machineOutside (letters m).1 prog j u v⟩

end Presentation.Choice.Saved
