import TerminalCoding
import TerminalMachine

/-! A fixed implementation of the three reads on unary stacks.
    Each completed division transfers one zero for each pair.
    Pass one discards odd layers. Pass two counts them. -/
namespace Terminal.Column
open Presentation.Choice.Machine (Word Digit Program)
open Output (Code Returns Realizes)
open Coding (codes pair unpair unpair_pair pair_unpair)

def table (tailOnly : Bool) : Program 24 := fun i =>
  match i.val with
  | 0 => .pop 6 (fun _ => 1)
  | 1 => .pop 5 (fun _ => 2)
  | 2 => .swap 3
  | 3 => .push 0 4
  | 4 => .swap 0
  | 5 => .swap 0
  | 6 => if tailOnly then .swap 15 else .push 1 7
  | 7 => .swap 8
  | 8 => .pop 13 (fun _ => 9)
  | 9 => .pop 16 (fun _ => 10)
  | 10 => .swap 11
  | 11 => .push 0 12
  | 12 => .swap 8
  | 13 => .swap 14
  | 14 => .pop 15 (fun a => if a = 0 then 14 else 15)
  | 15 => .halt false
  | 16 => .swap 17
  | 17 => .pop 15 (fun a => if a = 0 then 18 else 21)
  | 18 => .swap 19
  | 19 => .push 0 20
  | 20 => .swap 17
  | 21 => .push 0 22
  | 22 => .push 1 7
  | _ => .swap 6

def column : Code := ⟨24,table false,0⟩
def row : Code := ⟨24,table false,23⟩
def tail : Code := ⟨24,table true,0⟩

private def zeros (n : Nat) (w : Word) : Word := List.replicate n 0 ++ w

private theorem more (n : Nat) (w : Word) : zeros (n+1) w = 0 :: zeros n w := by
  simp only [zeros,List.replicate_succ,List.cons_append]

private theorem endZero (n : Nat) (w : Word) : zeros n (0::w) = zeros (n+1) w := by
  induction n with
  | zero => rfl
  | succ n ih => rw [more,ih,← more]

private theorem empty (n : Nat) : zeros n [] = List.replicate n 0 :=
  List.append_nil _

private def PairStep (p : Program 24) (i : Fin 24) :=
  ∀ l r u, Returns p i (0::l) r u → Returns p i l (0::0::r) u

private theorem first (b : Bool) : PairStep (table b) 0 := by
  intro l r u h
  exact .cons rfl (.cons rfl (.swap rfl (.push rfl (.swap rfl h))))

private theorem second : PairStep (table false) 8 := by
  intro l r u h
  exact .cons rfl (.cons rfl (.swap rfl (.push rfl (.swap rfl h))))

private theorem pairs {p : Program 24} {i : Fin 24} (step : PairStep p i)
    (n : Nat) {l r u : Word} (h : Returns p i (zeros n l) r u) :
    Returns p i l (zeros (2*n) r) u := by
  induction n generalizing l with
  | zero => exact h
  | succ n ih =>
    rw [Nat.mul_succ,more,more]
    rw [← endZero] at h
    exact step _ _ _ (ih h)

/-- The first pass ends at 6 with just the unpaired quotient on the left. -/
private theorem discard (j m : Nat) {b : Bool} {u : Word}
    (h : Returns (table b) 6 (zeros m []) [] u) :
    Returns (table b) 0 [] (zeros (pair j m) []) u := by
  induction j with
  | zero =>
    rw [pair]
    exact pairs (first b) m (.nil rfl h)
  | succ j ih =>
    rw [pair,← endZero]
    exact pairs (first b) _ (.cons rfl (.nil rfl (.swap rfl ih)))

/-- On an even layer skip the transferred pairs and the separator. -/
private theorem skip (n : Nat) (w : Word) :
    Returns (table false) 14 [] (zeros n (1::w)) w := by
  induction n with
  | zero => exact .cons rfl (.halt rfl)
  | succ n ih => rw [more]; exact .cons rfl ih

/-- On an odd layer transfer the zeros back, stopping at the separator. -/
private theorem restore (n : Nat) {w l u : Word}
    (h : Returns (table false) 21 (zeros n l) w u) :
    Returns (table false) 17 l (zeros n (1::w)) u := by
  induction n generalizing l with
  | zero => exact .cons rfl h
  | succ n ih =>
    rw [more]
    rw [← endZero] at h
    exact .cons rfl (.swap rfl (.push rfl (.swap rfl (ih h))))

private theorem count (k a c : Nat) :
    Returns (table false) 8 (1::zeros c []) (zeros (pair k a) []) (zeros (c+k) []) := by
  induction k generalizing c with
  | zero =>
    rw [pair]
    exact pairs second a (.nil rfl (.swap rfl (skip a _)))
  | succ k ih =>
    rw [pair,← endZero,show c+k.succ = c+1+k by omega]
    have e := ih (c+1)
    rw [more] at e
    exact pairs second _ (.cons rfl (.nil rfl (.swap rfl
      (restore _ (.push rfl (.push rfl (.swap rfl e)))))))

private theorem start (k a : Nat) :
    Returns (table false) 6 (zeros (pair k a) []) [] (zeros k []) := by
  have e := count k a 0
  rw [Nat.zero_add] at e
  exact .push rfl (.swap rfl e)

theorem first_run : Realizes row codes.row := by
  intro n
  obtain ⟨k,a,h⟩ : ∃ k a, n = pair k a := ⟨_,_,(pair_unpair n).symm⟩
  subst n
  change Returns (table false) 23 [] _ (List.replicate (unpair (pair k a)).1 0)
  rw [unpair_pair,← empty,← empty]
  exact .swap rfl (start k a)

theorem tail_run : Realizes tail (fun n => (unpair n).2) := by
  intro n
  obtain ⟨j,m,h⟩ : ∃ j m, n = pair j m := ⟨_,_,(pair_unpair n).symm⟩
  subst n
  change Returns (table true) 0 [] _ (List.replicate (unpair (pair j m)).2 0)
  rw [unpair_pair,← empty,← empty]
  exact discard j m (b := true) (.swap rfl (.halt rfl))

theorem column_run : Realizes column codes.col := by
  intro n
  obtain ⟨j,k,a,h⟩ : ∃ j k a, n = codes.index j k a := ⟨_,_,_,(codes.decode n).symm⟩
  subst n
  rw [codes.col_index,← empty,← empty]
  exact discard j (pair k a) (start k a)

end Terminal.Column
