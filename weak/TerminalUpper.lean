import TerminalSyntax
import TerminalPaths
import PlugOnce

/-! Explicit Boolean matrices. Count none permits any positive number
    of identical holes. Count (some k) requires k + 1. -/
namespace Terminal.Cert
open Presentation
open Presentation.Choice

def target (n : Nat) : Term 4 :=
  if closed (term n) then term n else .sym 0

theorem target_closed (n : Nat) : (target n).Closed := by
  unfold target
  split
  · exact (closed_iff _).mp ‹_›
  · trivial

theorem target_encode {x : Term 4} (h : x.Closed) : target (encode x) = x := by
  rw [target,term_encode,ite_eq_left ((closed_iff _).mpr h)]

def checkEnd (R : System 4) (x y : Term 4) (r : List Nat) : Bool :=
  match replay R x r with
  | none => false
  | some z => decide (emit z = emit y)

theorem checkEnd_iff (R : System 4) (x y : Term 4) (r : List Nat) :
    checkEnd R x y r = true ↔ replay R x r = some y := by
  unfold checkEnd
  cases replay R x r <;> simp only [emit_eq,Bool.false_eq_true,Option.some.injEq,
    reduceCtorEq,iff_self]

/-- The same t replaces every hole. No normalization after filling. -/
def test (R : System 4) (x : Term 4) (p : Pattern 4) (n c : Nat) : Bool :=
  checkEnd R x (p.fill (target n)) (unpack c)

theorem test_iff (R : System 4) (x : Term 4) (p : Pattern 4) :
    Once.Produces R x p ↔ ∀ n, ∃ c, test R x p n c = true := by
  constructor
  · intro h n
    obtain ⟨r,e⟩ := replay_iff.mpr (h _ (target_closed n))
    exact ⟨pack r,by rw [test,checkEnd_iff,unpack_pack]; exact e⟩
  · intro h t ht
    obtain ⟨c,e⟩ := h (encode t)
    rw [test,checkEnd_iff,target_encode ht] at e
    exact replay_sound e

def countOK (q : Option Nat) (p : Pattern 4) : Bool :=
  match q with
  | none => 0 < holes p
  | some k => decide (holes p = k+1)

def proper : Pattern 4 → Bool
  | .app _ _ => true
  | _ => false

def legal (q : Option Nat) (p : Pattern 4) := proper p && countOK q p

def accept (R : System 4) (q : Option Nat) (x : Term 4) (p : Pattern 4)
    (n c : Nat) := legal q p && test R x p n c

theorem accept_iff (R : System 4) (q : Option Nat) (x : Term 4) (p : Pattern 4) :
    legal q p = true ∧ Once.Produces R x p ↔ ∀ n, ∃ c, accept R q x p n c = true := by
  rw [test_iff]
  constructor
  · rintro ⟨h,g⟩ n
    obtain ⟨c,e⟩ := g n
    exact ⟨c,Bool.and_eq_true_iff.mpr ⟨h,e⟩⟩
  · intro h
    obtain ⟨_,e⟩ := h 0
    refine ⟨(Bool.and_eq_true_iff.mp e).1,fun n => ?_⟩
    obtain ⟨c,f⟩ := h n
    exact ⟨c,(Bool.and_eq_true_iff.mp f).2⟩

def Works (R : System 4) (q : Option Nat) (x : Term 4) :=
  ∃ p, countOK q p = true ∧ Once.Produces R x p

/-- A bare-hole witness already reaches K t for every closed t.
    This changes neither the source nor the required multiplicity. -/
theorem proper_iff (R : System 4) (q : Option Nat) (x : Term 4) :
    Works R q x ↔ ∃ p, legal q p = true ∧ Once.Produces R x p := by
  constructor
  · rintro ⟨p,h,g⟩
    cases p with
    | fixed t =>
      cases q <;> cases h
    | hole =>
      refine ⟨.app (.fixed (.sym 0)) .hole,?_,fun t ht => g (.sym 0 ◇ t) ⟨trivial,ht⟩⟩
      exact Bool.and_eq_true_iff.mpr ⟨rfl,h⟩
    | app p r => exact ⟨.app p r,Bool.and_eq_true_iff.mpr ⟨rfl,h⟩,g⟩
  · rintro ⟨p,h,g⟩
    exact ⟨p,(Bool.and_eq_true_iff.mp h).2,g⟩

def withSource (R : System 4) (q : Option Nat) (x : Term 4) (w n c : Nat) :=
  accept R q x (pattern w) n c

def generate (R : System 4) (q : Option Nat) (w n c : Nat) :=
  accept R q (candidate w).1 (candidate w).2 n c

theorem withSource_iff (R : System 4) (q : Option Nat) (x : Term 4) :
    Works R q x ↔ ∃ w, ∀ n, ∃ c, withSource R q x w n c = true := by
  rw [proper_iff]
  constructor
  · rintro ⟨p,h,g⟩
    refine ⟨encodePat p,?_⟩
    unfold withSource
    rw [pattern_encode]
    exact (accept_iff ..).mp ⟨h,g⟩
  · rintro ⟨w,g⟩
    exact ⟨pattern w,(accept_iff ..).mpr g⟩

theorem generate_iff (R : System 4) (q : Option Nat) :
    (∃ x, Works R q x) ↔ ∃ w, ∀ n, ∃ c, generate R q w n c = true := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨p,h,g⟩ := (proper_iff ..).mp h
    refine ⟨encodePair x p,?_⟩
    unfold generate
    rw [candidate_encode]
    exact (accept_iff ..).mp ⟨h,g⟩
  · rintro ⟨w,g⟩
    exact ⟨(candidate w).1,(proper_iff ..).mpr
      ⟨(candidate w).2,(accept_iff ..).mpr g⟩⟩

def mode (single : Bool) : Option Nat := if single then some 0 else none

theorem admits_iff (R : System 4) (single : Bool) :
    Admits R single ↔ ∃ w, ∀ n, ∃ c, generate R (mode single) w n c = true := by
  rw [← generate_iff]
  have a (p : Pattern 4) : countOK (mode single) p = true ↔
      0 < holes p ∧ (single = true → holes p = 1) := by
    cases single <;> simp [mode,countOK] <;> omega
  constructor
  · rintro ⟨x,p,u,h,g⟩
    exact ⟨x,p,(a p).mpr ⟨u,h⟩,g⟩
  · rintro ⟨x,p,u,g⟩
    exact ⟨x,p,((a p).mp u).1,((a p).mp u).2,g⟩

theorem exactly_iff (R : System 4) (k : Nat) :
    Signal.Exactly R (k+1) ↔ ∃ w, ∀ n, ∃ c, generate R (some k) w n c = true := by
  rw [← generate_iff]
  simp only [Signal.Exactly,Works,countOK,decide_eq_true_iff,Once.Produces]

end Terminal.Cert
