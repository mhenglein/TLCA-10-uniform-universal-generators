import RowResult

/-! Semantic controls. In the last example one can pay arbitrarily much
    by changing inputs, but no input can support a universal pattern. -/
namespace Signal
open Presentation.Choice (Admits)

def live : Program 1 := ⟨0,fun _ => .pulse 0⟩
def silent : Program 1 := ⟨0,fun _ => .swap 0⟩

theorem live_yes (s : Bool) : Admits (table live) s := by
  have h (k : Nat) : Run live (initial live 0) k (initial live 0) := by
    induction k with
    | zero => exact .stop
    | succ k ih =>
      rw [Nat.add_comm k 1]
      exact .go (op := .pulse 0) rfl ih
  exact (table_iff live s).mpr ⟨0,fun b => ⟨_,_,Nat.lt_succ_self b,h (b+1)⟩⟩

theorem silent_no (s : Bool) : ¬ Admits (table silent) s := by
  have none {c d k} (h : Run silent c k d) : k = 0 := by
    induction h with
    | stop => rfl
    | go h _ ih => rw [← h,ih]; rfl
  intro g
  obtain ⟨i,h⟩ := necessary g
  obtain ⟨k,d,gt,r⟩ := h 0
  exact Nat.ne_of_gt gt (none r)

/-- Pop one bit per pulse. On empty, keep popping silently. -/
def countdown : Program 2 :=
  ⟨0,Fin.cases (.pop 0 1 1) (fun _ => .pulse 0)⟩

theorem countdown_run (i : Nat) : Run countdown (initial countdown i) i (initial countdown 0) := by
  induction i with
  | zero => exact .stop
  | succ i ih =>
    have u : Run countdown ⟨1,List.replicate i false,[]⟩ (1+i) (initial countdown 0) :=
      .go (op := .pulse 0) rfl ih
    have v : Run countdown ⟨0,false::List.replicate i false,[]⟩ (0+(1+i)) (initial countdown 0) :=
      .go (op := .pop 0 1 1) rfl u
    rw [Nat.zero_add,Nat.add_comm] at v
    unfold initial
    rw [List.replicate_succ]
    exact v

theorem countdown_bound {c d k} (h : Run countdown c k d) : k ≤ c.r.length + c.q.val := by
  induction h with
  | stop => exact Nat.zero_le _
  | @go q r l k d op e _ ih =>
    subst op
    cases q using Fin.cases with
    | zero =>
      cases r with
      | nil => exact Nat.le_trans (Nat.le_of_eq (Nat.zero_add _)) ih
      | cons a r =>
        cases a <;>
          change k ≤ r.length + 1 at ih <;>
          change 0+k ≤ r.length+1+0 <;> omega
    | succ q =>
      have eq : q = 0 := by omega
      subst q
      change k ≤ r.length + 0 at ih
      change 1+k ≤ r.length + 1
      omega

theorem countdown_no (s : Bool) : ¬ Admits (table countdown) s := by
  intro g
  obtain ⟨i,h⟩ := necessary g
  obtain ⟨k,d,gt,r⟩ := h i
  have le := countdown_bound r
  simp only [initial,List.length_replicate] at le
  exact Nat.not_lt_of_le (show k ≤ i + 0 from le) gt

end Signal
