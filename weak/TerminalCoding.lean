import TerminalRows

/-! The pairing used in §42. Peel off one odd layer for each unit
    in the first coordinate. The final even layer gives the second. -/
namespace Terminal.Coding

def pair : Nat → Nat → Nat
  | 0, m => 2*m
  | j+1, m => 2*pair j m + 1

theorem formula (j m : Nat) : pair j m + 1 = 2^j * (2*m+1) := by
  induction j with
  | zero => simp [pair]
  | succ j ih =>
    rw [pair,Nat.pow_succ,Nat.mul_comm (2^j),Nat.mul_assoc,← ih]
    omega

def unpair (n : Nat) : Nat × Nat :=
  if n % 2 = 0 then (0, n/2)
  else
    let q := unpair (n/2)
    (q.1+1, q.2)
termination_by n
decreasing_by omega

theorem unpair_pair (j m : Nat) : unpair (pair j m) = (j,m) := by
  induction j with
  | zero =>
    rw [pair,unpair,ite_eq_left (by omega),show 2*m/2 = m by omega]
  | succ j ih =>
    rw [pair,unpair,ite_eq_right (by omega),show (2*pair j m+1)/2 = pair j m by omega,ih]

theorem pair_unpair (n : Nat) : pair (unpair n).1 (unpair n).2 = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [unpair]
    split
    · change pair 0 (n/2) = n
      rw [pair]
      omega
    · change pair ((unpair (n/2)).1+1) (unpair (n/2)).2 = n
      rw [pair,ih (n/2) (by omega)]
      omega

def codes : Codes where
  index j k a := pair j (pair k a)
  row n := (unpair n).1
  col n := (unpair (unpair n).2).1
  bound n := (unpair (unpair n).2).2
  row_index j k a := by simp only [unpair_pair]
  col_index j k a := by simp only [unpair_pair]
  bound_index j k a := by simp only [unpair_pair]
  decode n := by rw [pair_unpair,pair_unpair]

/-- The first four printing positions of §42 and a triple with all
    coordinates nonzero. -/
theorem examples :
    codes.index 0 0 0 = 0 ∧ codes.index 0 1 0 = 2 ∧
    codes.index 0 2 0 = 6 ∧ codes.index 0 3 0 = 14 ∧
    codes.index 2 3 4 = 571 := by decide

end Terminal.Coding
