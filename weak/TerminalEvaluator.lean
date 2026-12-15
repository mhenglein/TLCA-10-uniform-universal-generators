import TerminalBounded
import TerminalPrimitiveSKI
import TerminalColumn

/-! A pure evaluator built directly from a predicate expression.
    The instance is a single ordinary argument, supplied after compilation. -/
namespace Terminal.Matrix
open WeakCL T Presentation Presentation.Choice
open Machine (E v lam lam_closed fire x2)
open Output (compile compile_closed compile_run)
open Column (row column tail column_run tail_run)
open Coding (codes)
open Prim (holds args3 args4 choose leastBound code_closed code_run)

private def rowExpr : E 2 := .lit (compile row) ◆ v 0
private def test (f : Prim 4) : E 2 :=
  .lit (leastBound f).code ◆ v 1 ◆ rowExpr ◆ (.lit (compile column) ◆ v 0)
    ◆ (.lit (compile tail) ◆ (.lit (compile tail) ◆ v 0))

private def body (f : Prim 4) : E 2 :=
  .lit (foldNum K S) ◆ (.lit choose.code ◆ rowExpr ◆ v 0 ◆ test f)

def worker (f : Prim 4) := lam (body f)
def evaluator (f : Prim 4) (e : Nat) := worker f ⬝ num e

theorem worker_closed (f : Prim 4) : (worker f).Closed true := by
  have r : Machine.pureE rowExpr := ⟨compile_closed row,trivial⟩
  have q : Machine.pureE (test f) :=
    ⟨⟨⟨⟨code_closed _,trivial⟩,r⟩,compile_closed _,trivial⟩,
      compile_closed _,compile_closed _,trivial⟩
  exact lam_closed _ ⟨fold_closed trivial trivial,⟨⟨code_closed _,r⟩,trivial⟩,q⟩

theorem evaluator_closed (f : Prim 4) (e : Nat) : (evaluator f e).Closed true :=
  ⟨worker_closed f,num_closed e⟩

private theorem app {a b x y : T} (u : Red a b) (w : Red x y) :
    Red (a ⬝ x) (b ⬝ y) := (u.left _).trans (w.right _)

private theorem test_run (f : Prim 4) (e n : Nat) :
    Red (eval (Sum.elim (x2 (num e) (num n)) Empty.elim) (test f))
      (num ((leastBound f).run (args4 e (codes.row n) (codes.col n) (codes.bound n)))) := by
  have bound : Red (compile tail ⬝ (compile tail ⬝ num n)) (num (codes.bound n)) :=
    ((compile_run tail_run n).right _).trans (compile_run tail_run _)
  have r := (compile_run Column.first_run n).right ((leastBound f).code ⬝ num e)
  exact (app (app r (compile_run column_run n)) bound).trans (code_run (leastBound f)
    (args4 e (codes.row n) (codes.col n) (codes.bound n)))

/-- The selected row, with exactly the original index as the fallback. -/
theorem select (f : Prim 4) (e n : Nat) :
    choose.run (args3 (codes.row n) n
      ((leastBound f).run (args4 e (codes.row n) (codes.col n) (codes.bound n)))) =
    value codes (holds f e) n := by
  rw [Prim.choose_run]
  unfold value
  split
  · rename_i good
    rw [ite_eq_left ((Prim.leastBound_iff ..).mp good)]
  · rename_i bad
    rw [ite_eq_right (fun h => bad ((Prim.leastBound_iff ..).mpr h))]

theorem computes (f : Prim 4) (e : Nat) :
    Computes (evaluator f e) (value codes (holds f e)) := by
  intro n
  apply (fire (body f) (x2 (num e) (num n))).trans
  have args := app (((compile_run Column.first_run n).right choose.code).left (num n)) (test_run f e n)
  have chosen := args.trans (code_run choose (args3 (codes.row n) n
    ((leastBound f).run (args4 e (codes.row n) (codes.col n) (codes.bound n)))))
  rw [select] at chosen
  exact (Steps.right chosen (foldNum K S)).trans (fold_payload _)

end Terminal.Matrix
