import TerminalMonitor

/-! Recover a Scott numeral from a chain of bare S letters above K.
    Only the chain changes with the parameter. -/
namespace Terminal.NormalInput
open WeakCL T Presentation Presentation.Choice
open Machine (E v lam lam_closed fire x3)

def chain : Nat → T
  | 0 => K
  | n+1 => S ⬝ chain n

theorem normalS {a : T} (h : Normal a) : Normal (S ⬝ a) := by
  intro _ e
  cases e with
  | left r => cases r
  | right r => exact h r

theorem normalS2 {a b : T} (h : Normal a) (k : Normal b) : Normal (S ⬝ a ⬝ b) := by
  intro _ e
  cases e with
  | left r => exact normalS h r
  | right r => exact k r

theorem chain_spec (e : Nat) : (chain e).Closed true ∧ Normal (chain e) := by
  induction e with
  | zero => exact ⟨trivial,normal_K⟩
  | succ _ ih => exact ⟨⟨trivial,ih.1⟩,normalS ih.2⟩

/- P a n x →* x a n.  A a n m →* P a (push n). -/
private def packBody : E 3 := v 0 ◆ v 2 ◆ v 1
private def P := lam packBody
private def stepBody : E 3 := .lit P ◆ v 2 ◆ (.lit push ◆ v 1)
private def A := lam stepBody
def cell (i : Nat) := P ⬝ A ⬝ num i

private theorem cell_closed (i : Nat) : (cell i).Closed true := by
  have p : P.Closed true := lam_closed _ ⟨⟨trivial,trivial⟩,trivial⟩
  exact ⟨⟨p,lam_closed stepBody ⟨⟨p,trivial⟩,push_closed,trivial⟩⟩,num_closed i⟩

private theorem unpack (i : Nat) (x : T) :
    Red (cell i ⬝ x) (x ⬝ A ⬝ num i) := fire packBody (x3 A (num i) x)

theorem advance (i : Nat) : Red (cell i ⬝ cell (i+1)) (cell (i+2)) := by
  refine (unpack i _).trans (((unpack (i+1) A).left _).trans ?_)
  have r : Red (A ⬝ A ⬝ num (i+1) ⬝ num i) (P ⬝ A ⬝ (push ⬝ num (i+1))) :=
    fire stepBody (x3 A (num (i+1)) (num i))
  rw [next_num] at r
  exact r

/-- A step of S shifts the two cells. K takes the first cell. -/
theorem shift (n i : Nat) :
    Red (chain n ⬝ cell i ⬝ cell (i+1)) (cell (i+n)) := by
  induction n generalizing i with
  | zero => exact .single .k
  | succ n ih =>
    rw [chain]
    refine .cons .s (((advance i).right _).trans ?_)
    rw [Nat.add_succ i n, ← Nat.succ_add]
    exact ih (i+1)

private def readBody : E 1 := v 0 ◆ .lit (cell 0) ◆ .lit (cell 1) ◆ .lit (K ⬝ I)
def reader := lam readBody

theorem reader_closed : reader.Closed true :=
  lam_closed _ ⟨⟨⟨trivial,cell_closed 0⟩,cell_closed 1⟩,trivial,rfl⟩

theorem decode (n : Nat) : Red (reader ⬝ chain n) (num n) := by
  have r := shift n 0
  rw [Nat.zero_add n] at r
  refine (fire readBody (fun _ => chain n)).trans ((r.left _).trans ?_)
  exact (unpack n _).trans (.cons (.left .k) (.single (.i rfl)))

end Terminal.NormalInput
