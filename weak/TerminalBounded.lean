import TerminalPrimitive
import TerminalRows

/-! Primitive recursive tests for the least simultaneous witness bound.
    Zero denotes truth. All bound variables range over naturals. -/
namespace Terminal.Prim

variable {n : Nat}

def one : Prim n := comp succ (fun _ => zero)

/-- On arguments (yes,no,t), return yes if t is zero and no otherwise. -/
def choose : Prim 3 := prec (proj 1) (proj 2)

def args2 (x y : Nat) : Args 2 := Fin.cases y (fun _ => x)
def args3 (x y z : Nat) := snoc (args2 x y) z
def args4 (x y z u : Nat) := snoc (args3 x y z) u

theorem choose_run (x y t : Nat) :
    choose.run (args3 x y t) = if t = 0 then x else y := by
  cases t <;> rfl

def branch (yes no test : Prim n) : Prim n :=
  comp choose (Fin.cases test (Fin.cases no (fun _ => yes)))

theorem branch_run (xs : Args n) (a b c : Prim n) :
    (branch a b c).run xs = if c.run xs = 0 then a.run xs else b.run xs :=
  choose_run _ _ _

def neg (a : Prim n) := branch one zero a
def both (a b : Prim n) := branch b one a

theorem neg_iff (a : Prim n) (xs : Args n) :
    (neg a).run xs = 0 ↔ ¬ a.run xs = 0 := by
  rw [neg,branch_run]
  split <;> simp_all [one,run]

theorem both_iff (a b : Prim n) (xs : Args n) :
    (both a b).run xs = 0 ↔ a.run xs = 0 ∧ b.run xs = 0 := by
  rw [both,branch_run]
  split <;> simp_all [one,run]

/-- Add an ignored argument, or exchange the two final arguments. -/
def ignoreLast (p : Prim n) : Prim (n+1) := comp p (fun i => proj i.succ)

def exchange (p : Prim (n+2)) : Prim (n+2) :=
  comp p (Fin.cases (proj 1) (Fin.cases (proj 0) (fun i => proj i.succ.succ)))

theorem exchange_run (p : Prim (n+2)) (xs : Args n) (a b : Nat) :
    (exchange p).run (snoc (snoc xs a) b) = p.run (snoc (snoc xs b) a) := by
  unfold exchange
  rw [run]
  apply congrArg p.run
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases <;> rfl

def before (p : Prim (n+1)) : Prim (n+1) :=
  prec zero (both (proj 0) (ignoreLast p))

theorem before_iff (p : Prim (n+1)) (xs : Args n) (a : Nat) :
    (before p).run (snoc xs a) = 0 ↔ ∀ i < a, p.run (snoc xs i) = 0 := by
  induction a with
  | zero => simp [before,prec_zero]
  | succ a ih =>
    unfold before at *
    rw [prec_succ,both_iff]
    change (_ = 0 ∧ p.run (snoc xs a) = 0) ↔ _
    rw [run_proj,last_snoc,ih]
    constructor
    · rintro ⟨h,t⟩ i hi
      by_cases e : i = a
      · exact e.symm ▸ t
      exact h i (by omega)
    · intro h
      exact ⟨fun i hi => h i (by omega),h a (by omega)⟩

/-- Test all entries up to and including the last argument. -/
private def raiseLast : Fin (n+1) → Prim (n+1) :=
  Fin.cases (comp succ (fun _ => proj 0)) (fun i => proj i.succ)

def through (p : Prim (n+1)) := comp (before p) raiseLast

theorem through_iff (p : Prim (n+1)) (xs : Args n) (a : Nat) :
    (through p).run (snoc xs a) = 0 ↔ ∀ i < a+1, p.run (snoc xs i) = 0 := by
  unfold through
  rw [run]
  have e : (fun i => (raiseLast i).run (snoc xs a)) = snoc xs (a+1) := by
    funext i
    cases i using Fin.cases <;> rfl
  rw [e,before_iff]

def someThrough (p : Prim (n+1)) := neg (through (neg p))

theorem someThrough_iff (p : Prim (n+1)) (xs : Args n) (a : Nat) :
    (someThrough p).run (snoc xs a) = 0 ↔ ∃ i < a+1, p.run (snoc xs i) = 0 := by
  rw [someThrough,neg_iff,through_iff]
  simp only [neg_iff]
  constructor
  · intro h
    apply Decidable.byContradiction
    exact fun nh => h (fun i hi w => nh ⟨i,hi,w⟩)
  · rintro ⟨i,hi,w⟩ h
    exact h i hi w

/-- The conventional order is (instance, row, column, time). -/
abbrev holds (f : Prim 4) (e j k a : Nat) := f.run (args4 e j k a) = 0

def covered (f : Prim 4) : Prim 4 :=
  exchange (through (exchange (someThrough f)))

theorem covered_iff (f : Prim 4) (e j k a : Nat) :
    (covered f).run (args4 e j k a) = 0 ↔ complete (holds f e) j k a := by
  unfold covered args4 args3 complete holds
  rw [exchange_run,through_iff]
  simp only [exchange_run,someThrough_iff,args4,args3]

def leastBound (f : Prim 4) := both (covered f) (before (neg (covered f)))

theorem leastBound_iff (f : Prim 4) (e j k a : Nat) :
    (leastBound f).run (args4 e j k a) = 0 ↔ valid (holds f e) j k a := by
  rw [leastBound,both_iff,covered_iff,valid]
  have q : (before (neg (covered f))).run (args4 e j k a) = 0 ↔
      ∀ i < a, (neg (covered f)).run (args4 e j k i) = 0 :=
    before_iff _ _ _
  rw [q]
  simp only [neg_iff,covered_iff]

/-- For testing a fixed pair only row zero may be productive. -/
def rowZero (q : Prim 3) : Prim 4 :=
  both (proj 2) (comp q (Fin.cases (proj 0) (Fin.cases (proj 1) (fun _ => proj 3))))

theorem rowZero_iff (q : Prim 3) (e j k s : Nat) :
    holds (rowZero q) e j k s ↔ j = 0 ∧ q.run (args3 e k s) = 0 := by
  unfold holds rowZero
  rw [both_iff]
  apply and_congr_right
  intro _
  rw [run]
  apply iff_of_eq
  apply congrArg (· = 0)
  apply congrArg q.run
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases <;> first | rfl | exact Fin.elim0 ‹Fin 0›

end Terminal.Prim
