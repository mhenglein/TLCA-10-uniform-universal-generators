import TerminalUpper
import TerminalNormalMatrix

/-! Upper and lower formulas with numerical data only. The arity and
    count are parameters. The input does not contain the choice symbol. -/
namespace Terminal.Cert
open Presentation Presentation.Choice
open WeakCL (T)

def ordinary : T → Bool
  | .K | .S | .I => true
  | .var _ => false
  | .app a b => ordinary a && ordinary b

theorem ordinary_iff (m : T) : ordinary m = true ↔ m.Closed true := by
  induction m <;> simp_all [ordinary,T.Closed]

def number (m : T) := encode (Four.put m)

/-- A decoded tree containing a free name or Z is replaced by K
    in the program position only. -/
def programAt (i : Nat) : T :=
  let m := Four.view (term i)
  if ordinary m then m else .K

theorem ordinary_program (i : Nat) : (programAt i).Closed true := by
  unfold programAt
  dsimp only
  split
  · exact (ordinary_iff _).mp ‹_›
  · trivial

theorem program_number {m : T} (h : m.Closed true) : programAt (number m) = m := by
  unfold programAt number
  rw [term_encode,Four.view_put h]
  exact ite_eq_left ((ordinary_iff _).mpr h)

/-- Optional range check for the convention of rejecting noncanonical codes. -/
theorem canonical (i : Nat) :
    decide (number (programAt i) = i) = true ↔ ∃ m : T, m.Closed true ∧ number m = i := by
  rw [decide_eq_true_iff]
  constructor
  · exact fun e => ⟨programAt i,ordinary_program i,e⟩
  · rintro ⟨m,h,rfl⟩
    rw [program_number h]

def switch : Bool → T → System 4
  | false => Four.gate
  | true => Unary.system

def verify (applied : Bool) (i w n c : Nat) :=
  test (switch applied (programAt i)) (candidate w).1 (candidate w).2 n c

def findPattern (applied : Bool) (q : Option Nat) (i a w n c : Nat) :=
  withSource (switch applied (programAt i)) q (term a) w n c

def findPair (applied : Bool) (q : Option Nat) (i w n c : Nat) :=
  generate (switch applied (programAt i)) q w n c

variable {m : T} (applied : Bool) (h : m.Closed true)
include h

/-- Test the supplied trees without changing them. If a hole count
    and a proper root are required, check legal separately. -/
theorem supplied (x : Term 4) (p : Pattern 4) :
    Once.Produces (switch applied m) x p ↔
      ∀ n, ∃ c, verify applied (number m) (encodePair x p) n c = true := by
  unfold verify
  rw [program_number h,candidate_encode]
  exact test_iff ..

theorem fixedSource (x : Term 4) (q : Option Nat) :
    Works (switch applied m) q x ↔
      ∃ w, ∀ n, ∃ c, findPattern applied q (number m) (encode x) w n c = true := by
  unfold findPattern
  rw [program_number h,term_encode]
  exact withSource_iff ..

theorem existence (single : Bool) :
    Admits (switch applied m) single ↔
      ∃ w, ∀ n, ∃ c, findPair applied (mode single) (number m) w n c = true := by
  unfold findPair
  rw [program_number h]
  exact admits_iff ..

theorem everyCount (k : Nat) :
    Signal.Exactly (switch applied m) (k+1) ↔
      ∃ w, ∀ n, ∃ c, findPair applied (some k) (number m) w n c = true := by
  unfold findPair
  rw [program_number h]
  exact exactly_iff ..

omit h

/-- Composition with the normal family. The input depends on neither
    the arity nor the demanded number of holes. -/
theorem lower (f : Prim 4) (e k : Nat) :
    (∃ j, ∀ t, ∃ s, Prim.holds f e j t s) ↔
      ∃ w, ∀ n, ∃ c, findPair applied (some k) (number (NormalInput.input f e)) w n c = true := by
  rw [← everyCount applied (NormalInput.normal f e).1]
  have r := NormalInput.everyCount f e k
  cases applied
  · exact r.2.symm
  · exact r.1.symm

theorem lowerSource (f : Prim 4) (e k : Nat) :
    (∃ j, ∀ t, ∃ s, Prim.holds f e j t s) ↔
      ∃ w, ∀ n, ∃ c, findPattern applied (some k) (number (NormalInput.input f e))
        (encode Concrete.source) w n c = true := by
  rw [← fixedSource applied (NormalInput.normal f e).1]
  simp only [Works,countOK,decide_eq_true_iff]
  have r := NormalInput.fixedSource f e k
  cases applied
  · exact r.2.symm
  · exact r.1.symm

theorem lowerAdmits (f : Prim 4) (e : Nat) (single : Bool) :
    (∃ j, ∀ t, ∃ s, Prim.holds f e j t s) ↔
      ∃ w, ∀ n, ∃ c, findPair applied (mode single)
        (number (NormalInput.input f e)) w n c = true := by
  rw [← existence applied (NormalInput.normal f e).1]
  have r := NormalInput.existence f e single
  cases applied
  · exact r.2.symm
  · exact r.1.symm

/-- The fixed testing pair passes the separate legality tests. -/
theorem fixedLegal (k : Nat) :
    Concrete.source.Closed ∧ legal (some k) (Concrete.pattern 0 k) = true ∧
      ∀ t : Term 4, t.Closed → ((Concrete.pattern 0 k).fill t).Closed := by
  obtain ⟨c,h,⟨p,q,e⟩,g⟩ := Concrete.legal 0 k
  have a : proper (Concrete.pattern 0 k) = true := by rw [e]; rfl
  exact ⟨c,Bool.and_eq_true_iff.mpr ⟨a,decide_eq_true h⟩,g⟩

theorem lowerTest (q : Prim 3) (e k : Nat) :
    (∀ t, ∃ s, q.run (Prim.args3 e t s) = 0) ↔
      ∀ n, ∃ c, verify applied (number (NormalInput.input q.rowZero e))
        (encodePair Concrete.source (Concrete.pattern 0 k)) n c = true := by
  rw [← supplied applied (NormalInput.normal _ _).1]
  have r := NormalInput.testing q e k
  cases applied
  · exact r.2.symm
  · exact r.1.symm

end Terminal.Cert
