import TerminalNumbers

/-! Small controls computed by the kernel. Indices refer to the list
    before that step. K, S, I and Z have indices 0, 1, 2 and 3. -/
namespace Terminal.Cert.Controls
open Presentation Presentation.Choice
open WeakCL (T)

def k : Term 4 := .sym 0
def s : Term 4 := .sym 1
def i : Term 4 := .sym 2
def z : Term 4 := .sym 3
def imm := Four.gate T.S
def app := Unary.system T.S
def twice : Pattern 4 := .app .hole .hole

/-- Bare Z only fires in the immediate system. In the applied system
    both results must retain the literal argument, even an open one. -/
theorem branches :
    checkEnd imm z (s ◇ k) [0] = true ∧
    checkEnd imm z (s ◇ (k ◇ i)) [1] = true ∧
    checkEnd imm z z [2] = false ∧
    (next app z).isEmpty = true ∧
    checkEnd app (z ◇ .param 5) (s ◇ k ◇ .param 5) [0] = true ∧
    checkEnd app (z ◇ .param 5) (s ◇ (k ◇ i) ◇ .param 5) [1] = true := by
  decide

theorem arities :
    (next app (k ◇ z)).isEmpty = true ∧
    checkEnd app (k ◇ z ◇ i ◇ s) (z ◇ s) [0] = true ∧
    checkEnd app (k ◇ z ◇ i ◇ s) (i ◇ s) [0] = false ∧
    checkEnd app (s ◇ (i ◇ z) ◇ (i ◇ k)) (s ◇ z ◇ k) [1,0] = true ∧
    (next (Four.table []) z).isEmpty = true ∧
    (next (Four.table [T.K,T.K]) z).length = 2 := by
  decide

/-- S K I a gives K a (I a). After choosing the first alternative
    on the left, either choose the second on the right or erase it. -/
theorem copies :
    checkEnd imm (s ◇ k ◇ i ◇ z)
      (k ◇ (s ◇ k) ◇ (i ◇ (s ◇ (k ◇ i)))) [0,1,3] = true ∧
    checkEnd app (s ◇ k ◇ i ◇ (z ◇ k))
      (k ◇ (s ◇ k ◇ k) ◇ (i ◇ (s ◇ (k ◇ i) ◇ k))) [0,1,3] = true ∧
    checkEnd imm (s ◇ k ◇ i ◇ z) (s ◇ k) [0,1,0] = true ∧
    checkEnd app (s ◇ k ◇ i ◇ (z ◇ k)) (s ◇ k ◇ k) [0,1,0] = true := by
  decide

theorem literal :
    legal none twice = true ∧ legal (some 1) twice = true ∧
    legal (some 0) twice = false ∧ legal none .hole = false ∧
    legal none (.app (.fixed k) (.fixed s)) = false ∧
    checkEnd imm (z ◇ z) (twice.fill z) [] = true ∧
    checkEnd app (z ◇ z) (twice.fill z) [] = true ∧
    checkEnd imm (z ◇ k) (twice.fill z) [] = false ∧
    checkEnd app (i ◇ k) k [] = false ∧
    checkEnd app (i ◇ k) k [0] = true := by
  decide

/-- The code for Z yields K as a program and Z as a target.
    A free name is retained only in an unrestricted term. -/
theorem separate :
    programAt (encode z) = T.K ∧ target (encode z) = z ∧
    target (encode (.param 3)) = k ∧ term (encode (.param 3)) = .param 3 := by
  rw [target_encode (x := z) trivial,term_encode]
  unfold programAt target
  rw [term_encode,term_encode]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem numeric (a : Bool) :
    findPair a (some 1) (number T.S) (encodePair (z ◇ z) twice) (encode z) 0 = true ∧
    findPair a (some 1) (number T.S) (encodePair (z ◇ k) twice) (encode z) 0 = false := by
  unfold findPair generate accept test
  simp only [program_number (m := T.S) trivial,candidate_encode,
    target_encode (x := z) trivial,unpack]
  exact ⟨rfl,rfl⟩

/-- Decimal data used in the worked example. No search bound. -/
theorem codes :
    number T.S = 16 ∧ encode z = 64 ∧
    encodePair (z ◇ z) twice = 5398592 ∧ encodePair (z ◇ k) twice = 674880 ∧
    pack [0,1,3] = 69 ∧ pack [0,1,0] = 13 := by
  decide

theorem digits (a : Bool) :
    findPair a (some 1) 16 5398592 64 0 = true ∧
    findPair a (some 1) 16 674880 64 0 = false := by
  obtain ⟨h,e,r,u,_⟩ := codes
  rw [← h,← e,← r,← u]
  exact numeric a

end Terminal.Cert.Controls
