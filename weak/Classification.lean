import Nonerasing
import Ground
import HeadBound

/-! An exact criterion and a terminating decision procedure.
    The empty alphabet has open terms but no closed targets. -/

namespace Presentation

variable {n : Nat} {R : Rules n}

/-- A single positive-arity symbol excludes every generator,
    independently of the contents of the rule bodies. -/
theorem uniform_ground (h : Uniform R) : Ground R := by
  intro j
  apply Classical.byContradiction
  intro pos
  obtain ⟨u,c,d⟩ := divergentOfUniform j h
  exact mixed (R := R) (h := .sym j) c trivial d (awakeImage R j (by omega)) h

theorem classify : Uniform R ↔ n = 0 ∨ Ground R ∧ Ground.Chain R := by
  constructor
  · intro h
    have g := uniform_ground h
    exact ((Ground.uniform_iff g).mp h).imp_right (fun s => ⟨g,s⟩)
  · rintro (rfl | ⟨g,s⟩)
    · exact emptyUniform R
    · exact (Ground.uniform_iff g).mpr (.inr s)

/-- For a nonempty signature the witness can be a single symbol. -/
theorem singleSource (i : Fin n) : Uniform R ↔ ∃ j, Generates R (.sym j) := by
  constructor
  · intro h
    have g := uniform_ground h
    exact (Ground.chain g i h).generate g
  · rintro ⟨_,h⟩
    exact h.uniform

/-- Exactly one hole, under an application. Both fixed terms are closed
    whenever the signature is inhabited. -/
def Proper (R : Rules n) :=
  ∃ (x a : Term n), (n ≠ 0 → x.Closed ∧ a.Closed) ∧
    ∀ t, t.Closed → Path R x (t ◇ a)

theorem proper_iff : Proper R ↔ Uniform R := by
  constructor
  · rintro ⟨x,a,_,g⟩
    exact ⟨x,.app .hole (.fixed a),.inl trivial,g⟩
  · intro h
    by_cases e : n = 0
    · subst n
      refine ⟨.param 0,.param 0,fun g => (g rfl).elim,fun t c => False.elim ?_⟩
      induction t with
      | sym i => exact Fin.elim0 i
      | param => exact c
      | app _ _ ih _ => exact ih c.1
    · obtain ⟨j,g⟩ := (singleSource (R := R) ⟨0,by omega⟩).mp h
      exact ⟨.sym j,.sym j,fun _ => ⟨trivial,trivial⟩,fun t c => g _ ⟨c,trivial⟩⟩

def decideUniform (R : Rules n) : Bool :=
  (List.finRange n).all (fun j => R.arity j == 0) && Ground.test R

theorem decideUniform_iff : decideUniform R = true ↔ Uniform R := by
  have all : (List.finRange n).all (fun j => R.arity j == 0) = true ↔ Ground R := by
    simp [Ground,List.all_eq_true]
  rw [decideUniform,Bool.and_eq_true,all]
  exact ⟨fun ⟨g,h⟩ => (Ground.test_iff g).mp h,
    fun h => ⟨uniform_ground h,(Ground.test_iff (uniform_ground h)).mpr h⟩⟩

namespace Check

def empty : Rules 0 := ⟨Fin.elim0,fun i => Fin.elim0 i⟩
def fork (last : Fin 2) : Rules 2 where
  arity _ := 0
  rhs j := if j = 0 then .sym 1 else .sym 0 ◇ .sym last

def loop : Rules 2 where
  arity _ := 0
  rhs j := if j = 0 then .sym 1 else .sym 0

def identity : Rules 1 where
  arity _ := 1
  rhs _ := .param 0

def grow : Rules 1 where
  arity _ := 1
  rhs _ := .sym 0 ◇ .param 0 ◇ .param 0

def pair : Rules 1 where
  arity _ := 2
  rhs _ := .param 1 ◇ .param 0

def mixedArity : Rules 2 where
  arity := Fin.cases 0 (fun _ => 1)
  rhs := Fin.cases (.sym 0 ◇ .sym 0) (fun _ => .sym 0)

theorem decisions :
    decideUniform empty = true ∧ decideUniform (fork 0) = true ∧
    decideUniform (fork 1) = false ∧ decideUniform loop = false ∧
    decideUniform identity = false ∧ decideUniform grow = false ∧
    decideUniform pair = false ∧ decideUniform mixedArity = false := by decide

theorem positive : Proper (fork 0) :=
  proper_iff.mpr (decideUniform_iff.mp (by decide))

theorem negative : ¬ Uniform (fork 1) := by
  intro h
  have p : decideUniform (fork 1) = false := by decide
  exact Bool.noConfusion (p.symm.trans (decideUniform_iff.mpr h))

end Check
end Presentation
