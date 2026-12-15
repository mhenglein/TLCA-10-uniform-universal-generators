import TerminalMonitor

/-! A least finite bound for each initial segment of a row. The predicate
    is for one fixed instance. The coding laws alone suffice here. -/
namespace Terminal
open WeakCL

structure Codes where
  index : Nat → Nat → Nat → Nat
  row : Nat → Nat
  col : Nat → Nat
  bound : Nat → Nat
  row_index : ∀ j k a, row (index j k a) = j
  col_index : ∀ j k a, col (index j k a) = k
  bound_index : ∀ j k a, bound (index j k a) = a
  decode : ∀ n, index (row n) (col n) (bound n) = n

def Productive (R : Nat → Nat → Nat → Prop) (j : Nat) := ∀ k, ∃ a, R j k a

private def complete (R : Nat → Nat → Nat → Prop) (j k a : Nat) :=
  ∀ i < k+1, ∃ s < a+1, R j i s

private def valid (R : Nat → Nat → Nat → Prop) (j k a : Nat) :=
  complete R j k a ∧ ∀ b < a, ¬ complete R j k b

def value (c : Codes) (R : Nat → Nat → Nat → Prop)
    [∀ j k s, Decidable (R j k s)] (n : Nat) : Nat :=
  letI : Decidable (valid R (c.row n) (c.col n) (c.bound n)) := by
    unfold valid complete
    infer_instance
  if valid R (c.row n) (c.col n) (c.bound n) then c.row n else n

variable {c : Codes} {R : Nat → Nat → Nat → Prop} {j k a b : Nat}

private theorem complete_some (h : Productive R j) (k : Nat) :
    ∃ a, complete R j k a := by
  induction k with
  | zero =>
    obtain ⟨s,e⟩ := h 0
    refine ⟨s,fun i l => ?_⟩
    have : i = 0 := by omega
    exact ⟨s,Nat.lt_succ_self _,this.symm ▸ e⟩
  | succ k ih =>
    obtain ⟨a,q⟩ := ih
    obtain ⟨s,e⟩ := h (k+1)
    refine ⟨max a s,fun i l => ?_⟩
    by_cases f : i = k+1
    · exact ⟨s,by omega,f.symm ▸ e⟩
    obtain ⟨t,m,u⟩ := q i (by omega)
    exact ⟨t,by omega,u⟩

private theorem least (h : complete R j k a) : ∃ b, valid R j k b := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases f : ∃ b < a, complete R j k b
    · obtain ⟨b,l,e⟩ := f
      exact ih b l e
    exact ⟨a,h,fun b l e => f ⟨b,l,e⟩⟩

private theorem unique (e : valid R j k a) (f : valid R j k b) : a = b := by
  exact Nat.le_antisymm (Nat.le_of_not_lt (fun l => e.2 b l f.1))
    (Nat.le_of_not_lt (fun l => f.2 a l e.1))

variable [∀ j k s, Decidable (R j k s)]

theorem row_code (h : Productive R j) (k : Nat) :
    ∃ n, value c R n = j ∧ c.col n = k := by
  obtain ⟨_,e⟩ := complete_some h k
  obtain ⟨a,f⟩ := least e
  refine ⟨c.index j k a,?_,c.col_index ..⟩
  unfold value
  split
  · exact c.row_index ..
  · rename_i bad
    rw [c.row_index,c.col_index,c.bound_index] at bad
    exact (bad f).elim

/-- Only the row being read has to fail. Other rows may be productive. -/
theorem finite_fibre (fail : ¬ Productive R j) : ∃ N, ∀ n, value c R n = j → n < N := by
  obtain ⟨i,miss⟩ := Classical.not_forall.mp fail
  have few : Bdd (fun n => ∃ k ∈ List.range i, ∃ a, valid R j k a ∧ n = c.index j k a) := by
    apply Bdd.list (p := fun k n => ∃ a, valid R j k a ∧ n = c.index j k a)
    intro k _
    apply Bdd.unique
    rintro _ _ ⟨a,e,rfl⟩ ⟨b,f,rfl⟩
    rw [unique e f]
  have extra : Bdd (fun n => n = j) := .unique fun _ _ a b => a.trans b.symm
  apply (few.union extra).mono
  intro n e
  unfold value at e
  split at e
  · rename_i ok
    subst j
    refine .inl ⟨c.col n,List.mem_range.mpr ?_,c.bound n,ok,(c.decode n).symm⟩
    apply Nat.lt_of_not_le
    intro l
    obtain ⟨s,_,w⟩ := ok.1 i (Nat.lt_succ_of_le l)
    exact miss ⟨s,w⟩
  · exact .inr e

theorem finite_fibres (h : ¬ ∃ j, Productive R j) : FiniteFibres (value c R) :=
  fun j => finite_fibre fun p => h ⟨j,p⟩

theorem finite_fibres_iff : FiniteFibres (value c R) ↔ ¬ ∃ j, Productive R j := by
  refine ⟨?_,finite_fibres⟩
  rintro f ⟨j,h⟩
  obtain ⟨N,b⟩ := f j
  have cols : Bdd (fun k => ∃ n ∈ List.range N, c.col n = k) :=
    Bdd.list (p := fun n k => c.col n = k)
      (fun _ _ => .unique fun _ _ u v => u.symm.trans v)
  obtain ⟨k,bound⟩ := cols
  obtain ⟨n,v,e⟩ := row_code (c := c) h k
  exact Nat.lt_irrefl k (bound k ⟨n,List.mem_range.mpr (b n v),e⟩)

end Terminal
