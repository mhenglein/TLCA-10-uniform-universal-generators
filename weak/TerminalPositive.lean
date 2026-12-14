import TerminalProgram
import Register

/-! The positive construction for either gate. Both copies receive an
    argument before the choice. The reader and push program determine
    the source, while the common result also occurs in the pattern. -/
namespace Terminal
open WeakCL T Presentation.Choice Four Splice
open Presentation (Term Pattern)
open scoped Presentation
open Machine (E v lam fire x2)

def iterate (V u : T) : Nat → T
  | 0 => u
  | n+1 => V ⬝ iterate V u n

def Success (p : Plan) (V J w : T) :=
  ∀ t : Term 4, t.Closed → ∃ n : Nat,
    Red (stateWord p (true :: List.replicate n false)) w ∧
    Red (J ⬝ iterate V p.zero n) (view t)

def driver (V J : T) : E 2 :=
  .lit K ◆ (v 1 ◆ v 1 ◆ (v 0 ◆ .lit V ◆ .lit K)) ◆
    (v 0 ◆ .lit J ◆ (.lit K ◆ .lit I))

def startRun (V J : T) := lam (driver V J) ⬝ lam (driver V J)
def source (V J : T) := startRun V J ⬝ Z

/-- The target is the right argument of the second child state. -/
def display (p : Plan) (V J w : T) : Pattern 4 :=
  .app (.fixed (put (K ⬝ (startRun V J ⬝ reset))))
    (.app (.fixed (put (ctrl p ⬝ w))) .hole)

private def history (V : T) : Nat → T
  | 0 => Z
  | n+1 => history V n ⬝ V ⬝ K

private theorem unfoldRun (V J y : T) :
    Red (startRun V J ⬝ y)
      (K ⬝ (startRun V J ⬝ (y ⬝ V ⬝ K)) ⬝ (y ⬝ J ⬝ (K ⬝ I))) :=
  fire (driver V J) (x2 (lam (driver V J)) y)

private theorem advance (V J : T) (n : Nat) :
    Red (source V J) (startRun V J ⬝ history V n) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact ih.trans ((unfoldRun V J _).trans (.single .k))

private theorem applied (p : Plan) (x : T) {d a : T}
    (m : d ∈ alternatives (program p)) (r : Red d a) (c : a.Closed true) :
    Path (Unary.system (program p)) (put (Z ⬝ x)) (put (a ⬝ x)) := by
  apply Delay.openBox (t := put a) m
  · rwa [view_put c]
  · unfold Delay.Pure
    rwa [view_put c]

/-- On the same history an applied choice can reset or run the counter. -/
private theorem options (p : Plan) (V : T) (n : Nat) (x : T) :
    Path (Unary.system (program p)) (put (history V n ⬝ x)) (put (reset ⬝ x)) ∧
    Path (Unary.system (program p)) (put (history V n ⬝ x))
      (put (stage p (List.replicate n false) (iterate V p.zero n) ⬝ x)) := by
  induction n generalizing x with
  | zero =>
    exact ⟨applied p x (.tail _ (.head _)) (second_run p) reset_closed,
      applied p x (.head _) (first_run p) (initial_closed p)⟩
  | succ n ih =>
    rw [List.replicate_succ, iterate, history]
    obtain ⟨b,a⟩ := ih V
    have o : Ordinary (Unary.system (program p)) := ordinaryUnary _
    have rb := (reset_run V K).trans (.single .k)
    have ra := (run p (List.replicate n false) (iterate V p.zero n) V K).trans (.single .k)
    exact ⟨pair ((pair b .refl).trans (o rb)) .refl,
      pair ((pair a .refl).trans (o ra)) .refl⟩

variable {p : Plan} {V J w : T}

private theorem output (h : Success p V J w) (t : Term 4) (c : t.Closed) :
    Path (Unary.system (program p)) (put (source V J)) ((display p V J w).fill t) := by
  obtain ⟨n,u,v⟩ := h t c
  have o : Ordinary (Unary.system (program p)) := ordinaryUnary _
  have restart := (options p V n V).1
  have restart' := (pair restart .refl).trans (o ((reset_run V K).trans (.single .k)))
  have showState := (run p (List.replicate n false) (iterate V p.zero n) J (K ⬝ I)).trans
    (.cons (.left .k) (.single (.i rfl)))
  have read := (pair (options p V n J).2 .refl).trans
    (o (showState.trans ((u.right (ctrl p)).app v)))
  change Path _ _ (put (ctrl p ⬝ w) ◇ put (view t)) at read
  rw [put_view t c] at read
  exact (o ((advance V J n).trans (unfoldRun V J _))).trans
    (pair (pair .refl (pair .refl restart')) read)

/-- One closed source and one fixed application pattern work in both systems. -/
theorem witnesses (h : Success p V J w) :
    (put (source V J) : Term 4).Closed ∧
    holes (display p V J w) = 1 ∧
    (∃ l r, display p V J w = .app l r) ∧
    ∀ t : Term 4, t.Closed →
      ((display p V J w).fill t).Closed ∧
      Path (Unary.system (program p)) (put (source V J)) ((display p V J w).fill t) ∧
      Path (gate (program p)) (put (source V J)) ((display p V J w).fill t) := by
  refine ⟨put_closed _,rfl,⟨_,_,rfl⟩,?_⟩
  intro t c
  have y := output h t c
  exact ⟨⟨put_closed _,put_closed _,c⟩,y,y.map id (fun e => Unary.refines e)⟩

theorem generates (h : Success p V J w) (one : Bool) :
    Admits (Unary.system (program p)) one ∧ Admits (gate (program p)) one := by
  have a : Admits (Unary.system (program p)) one :=
    ⟨put (source V J),display p V J w,Nat.zero_lt_one,fun _ => rfl,output h⟩
  exact ⟨a, Unary.included a⟩

end Terminal
