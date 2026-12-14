import ListPrefix
import ClockBox
import Register

/-! The exact five-variable bracket of §31. Each copy of the first
input has its own list. Only the second slot is used for extraction. -/
namespace ParallelInput
open WeakCL T Presentation Presentation.Choice
open Machine (E v lam lam_closed fire x4)
open Interval.Sparse
open Clock (paint erase)
variable {f x y a b t u z : T}

def body : E 5 := v 4 ◆ v 4 ◆ v 3 ◆ (v 2 ◆ v 0) ◆ (v 1 ◆ v 3)
def program (f : T) := lam body ⬝ lam body ⬝ f
def branch (f : T) := S ⬝ program f ⬝ I

theorem codeClosed : (lam body).Closed true :=
  lam_closed body ⟨⟨⟨⟨trivial,trivial⟩,trivial⟩,trivial,trivial⟩,trivial,trivial⟩

theorem branchClosed (h : f.Closed true) : (branch f).Closed true :=
  ⟨⟨trivial,⟨codeClosed,codeClosed⟩,h⟩,rfl⟩

private def args (f a b x : T) : Fin 5 → T := Fin.cases x (x4 (lam body) f a b)

theorem update (f a b x : T) :
    Red (program f ⬝ a ⬝ b ⬝ x) (program f ⬝ (a ⬝ x) ⬝ (b ⬝ f)) :=
  fire body (args f a b x)

theorem initialPair (f y : T) : Red (branch f ⬝ y) (program f ⬝ y ⬝ y) :=
  .cons .s (.single (.right (.i rfl)))

theorem twoLists (f : T) : Computes (branch f) (program f) f := by
  have run (a b : T) (w : List T) :
      Red (w.foldl T.app (program f ⬝ a ⬝ b))
        (program f ⬝ w.foldl T.app a ⬝ orbit f b w.length) := by
    induction w generalizing a b with
    | nil => exact .refl
    | cons x w ih =>
      have h := ih (a ⬝ x) (b ⬝ f)
      have eq : orbit f (b ⬝ f) w.length = orbit f b (w.length+1) := by
        rw [Nat.add_comm,orbit_add]
        rfl
      rw [eq] at h
      exact (Silent.liftArgs (update f a b x) w).trans h
  intro y w
  exact (Silent.liftArgs (initialPair f y) w).trans (run y y w)

def display (l b f : T) := S ⬝ l ⬝ (S ⬝ (K ⬝ b) ⬝ (K ⬝ f))

def leftArm (f a : T) :=
  S ⬝ (S ⬝ (S ⬝ (K ⬝ lam body) ⬝ (K ⬝ lam body)) ⬝ (K ⬝ f)) ⬝ (S ⬝ (K ⬝ a) ⬝ I)

theorem bracket (f a b : T) :
    Red (program f ⬝ a ⬝ b) (display (leftArm f a) b f) :=
  fire (bindOne body) (x4 (lam body) f a b)

def input (f y : T) (w : List T) := w.foldl T.app (branch f ⬝ y)

/-- We may colour all external letters black, including free variables. -/
theorem liftInput (f y : T) (w : List T) :
    erase (input (paint f) (paint y) (w.map paint)) = input f y w := by
  have aux (l : List T) (u : T) :
      erase ((l.map paint).foldl T.app u) = l.foldl T.app (erase u) := by
    induction l generalizing u with
    | nil => rfl
    | cons a as ih => simp only [List.map_cons,List.foldl_cons,ih,erase,Clock.erasePaint]
  simp only [input,aux,branch,program,erase,Clock.eraseClosed codeClosed,Clock.erasePaint]

theorem expose (f y : T) (w : List T) :
    ∃ l, Red (input (paint f) (paint y) (w.map paint))
      (display l (paint (orbit f y w.length)) (paint f)) := by
  have eq (n) : orbit (paint f) (paint y) n = paint (orbit f y n) := by
    induction n with
    | zero => rfl
    | succ _ ih => exact congrArg (· ⬝ paint f) ih
  have h := (twoLists (paint f) (paint y) (w.map paint)).trans (bracket _ _ _)
  rw [List.length_map,eq] at h
  exact ⟨_,h⟩

end ParallelInput
