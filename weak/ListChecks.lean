import ListRecover
import SparseChecks

/-! Nonempty and unbounded use of the hypotheses. The final example
breaks the all-words implication with a resetting second input. -/
namespace ParallelInput.Checks
open WeakCL T RankProof Interval Interval.Sparse
open Presentation Presentation.Choice
open Machine (E v lam fire x2)

theorem dark : Four.loop.Closed true ∧ Retains Four.loop :=
  ⟨Four.loop_closed,dark_retains Four.loop_dark⟩

theorem empty (x : T) :
    Red (input Four.loop x []) (program Four.loop ⬝ x ⬝ x) := initialPair _ _

theorem sample (w : List T) :
    Red (input Four.loop Register.B w) (program Four.loop ⬝ Register.B ⬝ Register.B) := by
  have r (xs : List T) : Red (xs.foldl T.app Register.B) Register.B := by
    induction xs with
    | nil => exact .refl
    | cons a xs ih => exact (Silent.liftArgs (Register.reset a) xs).trans ih
  have p (n : Nat) : Red (orbit Four.loop Register.B n) Register.B := by
    induction n with
    | zero => exact .refl
    | succ _ ih => exact (ih.left _).trans (Register.reset _)
  exact (twoLists _ _ w).trans (Steps.app ((r w).right _) (p _))

theorem twoLetters : classes 0 T.I 1 K ∧ classes 0 T.I 1 S ∧ ¬ Conv K S := by
  have r : classes 0 T.I 0 T.I := Conv.refl _
  refine ⟨(r.letter (atoms 0).1).conv (Red.conv (.single (.i rfl))).symm,
    (r.letter (atoms 0).2.1).conv (Red.conv (.single (.i rfl))).symm,?_⟩
  intro e
  have := e.normal (by intro _ a; cases a) (by intro _ a; cases a)
  cases this

theorem erases : ¬ Retains (K ⬝ K) := by
  intro g
  have r : Red (stack [S] (K ⬝ K)) K := .single .k
  obtain ⟨_,p,_,h⟩ := g r (b := 0) (by simp [pool])
  cases p with
  | @cons _ y _ _ _ q =>
    cases q
    have := positive y
    simp only [nodes,weight] at h
    omega

def clear : E 2 := v 1 ◆ v 1 ◆ .lit S

theorem eraseWord (n : Nat) :
    Red (orbit (lam clear) (Counter.state S) n) (Counter.state S) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    exact (ih.left _).trans ((Counter.feed _ _).trans
      (fire clear (x2 (lam Counter.body) S)))

/-- A common literal exit at EVERY length is insufficient if the
repeated letter can discard an operand. The two words use different
commands from a single fixed finite pool. -/
theorem counter :
    ∃ b, Rep b (Counter.state S) ∧ lam clear ∈ pool b ∧ Counter.state S ∈ pool b ∧
      (∀ n, Red (orbit (lam clear) (Counter.state S) n) (Counter.state S)) ∧
      ¬ ∃ m, ∀ i, GoodAt b m (Counter.state S) i := by
  obtain ⟨b,e⟩ := Whole.uniform [Counter.state S,lam clear,lam Counter.advance,lam Counter.read]
    (fun t j => t ∈ pool j) (fun _ _ _ l m => pool_mono l m) covered
  have init : Counter.state S ∈ pool b := e _ (by simp)
  refine ⟨b,Represented.mem init,e _ (by simp),init,eraseWord,?_⟩
  rintro ⟨m,g⟩
  apply no_finite_payload_cover
  refine ⟨pool m,fun n => ?_⟩
  have start : classes b (Counter.state S) 0 (Counter.state S) := Conv.refl _
  have push : Rep b (lam Counter.advance) := Represented.mem (e _ (by simp))
  have read : Rep b (lam Counter.read) := Represented.mem (e _ (by simp))
  have h : classes b (Counter.state S) n (Counter.word n) := by
    have a := start.word (List.replicate n (lam Counter.advance)) (by
      intro t r
      have := (List.mem_replicate.mp r).2
      subst t
      exact push)
    rw [List.length_replicate,Nat.zero_add] at a
    exact a
  exact g _ _ ((h.letter read).conv (Counter.twoReads n).2.conv.symm)

end ParallelInput.Checks
