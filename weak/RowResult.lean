import RowTable

/-! One finite table per program. The same construction treats one hole,
    arbitrary positive multiplicity and each prescribed positive count. -/
namespace Signal
open WeakCL Key
open Presentation (Term Pattern)
open scoped Presentation
open Presentation.Choice (Admits Single Uniform holes)
variable {n : Nat} {p : Program n} {i : Nat}

def many (n : Nat) : Nat → T n
  | 0 => ♯mark
  | j+1 => many n j ⋄ ♯mark

theorem test (n j : Nat) :
    (write (many n j)).Closed ∧ light (many n j) = 0 ∧ marks (many n j) = j+1 := by
  induction j with
  | zero => exact ⟨trivial,rfl,rfl⟩
  | succ j ih =>
    refine ⟨⟨ih.1,trivial⟩,?_,?_⟩ <;>
      simp only [many,marks,light,price,ih.2.1,ih.2.2]

def fixedLight : Pattern (n+15) → Nat
  | .hole => 0
  | .fixed t => light (read t)
  | .app a b => fixedLight a + fixedLight b

theorem count (c : Pattern (n+15)) (j : Nat) :
    light (read (c.fill (write (many n j)))) = fixedLight c ∧
    (0 < holes c → j < marks (read (c.fill (write (many n j))))) := by
  induction c with
  | fixed t => exact ⟨rfl,fun h => (Nat.lt_irrefl 0 h).elim⟩
  | hole =>
    rw [Pattern.fill,read_write]
    exact ⟨(test n j).2.1,fun _ => by rw [(test n j).2.2]; omega⟩
  | app a b l r =>
    simp only [Pattern.fill,read,light,marks,fixedLight,holes,l.1,r.1]
    exact ⟨trivial,fun h => by have := l.2; have := r.2; omega⟩

theorem necessary {s : Bool} (h : Admits (table p) s) : Good p := by
  obtain ⟨x,c,hc,_,gen⟩ := h
  apply Classical.byContradiction
  intro bad
  obtain ⟨B,small⟩ := scarce bad (fixedLight c) (read x)
  have b := count c B
  have e := fromPath (gen (write (many n B)) (test n B).1)
  exact Nat.not_lt_of_le (small _ e (Nat.le_of_eq b.1)) (b.2 hc)

def witness (n i : Nat) : Pattern (n+15) :=
  .app (.fixed (write (guard n i))) .hole

def supplied (p : Program n) (i : Nat) :=
  ∀ t, t.Closed → Presentation.Choice.Path (table p) (write (start n)) ((witness n i).fill t)

theorem sufficient (h : Productive p i) : supplied p i := by
  intro t c
  have r := toPath (generate h (read t) (readClosed t c))
  rw [write,write_read] at r
  exact r

theorem admits (h : supplied p i) (s : Bool) : Admits (table p) s :=
  ⟨_,witness n i,Nat.zero_lt_one,fun _ => rfl,h⟩

theorem table_iff (p : Program n) (s : Bool) : Admits (table p) s ↔ Good p := by
  refine ⟨necessary,?_⟩
  rintro ⟨i,h⟩
  exact admits (sufficient h) s

theorem single_iff (p : Program n) : Single (table p) ↔ Good p := table_iff p true
theorem uniform_iff (p : Program n) : Uniform (table p) ↔ Good p := table_iff p false

/-- In the reduction for a supplied pair all inputs have the same productivity. -/
theorem supplied_iff (h : ∀ i, Productive p i → Productive p 0) :
    supplied p 0 ↔ Productive p 0 := by
  refine ⟨fun g => ?_,sufficient⟩
  obtain ⟨i,r⟩ := necessary (admits g true)
  exact h i r

def Exactly {m : Nat} (R : Presentation.Choice.System m) (k : Nat) :=
  ∃ (x : Term m) (c : Pattern m), holes c = k ∧
    ∀ t, t.Closed → Presentation.Choice.Path R x (c.fill t)

theorem exact_iff (p : Program n) (k : Nat) : Exactly (table p) (k+1) ↔ Good p := by
  constructor
  · rintro ⟨x,c,h,g⟩
    exact necessary (s := false) ⟨x,c,by omega,by simp,g⟩
  · rintro ⟨i,g⟩
    have one := sufficient g
    induction k with
    | zero => exact ⟨_,witness n i,rfl,one⟩
    | succ k ih =>
      obtain ⟨x,c,h,f⟩ := ih
      exact ⟨x ◇ write (start n),.app c (witness n i),congrArg Nat.succ h,
        fun t u => Presentation.Choice.pair (f t u) (one t u)⟩

end Signal
