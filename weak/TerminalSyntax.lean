import TerminalCoding

/-! Total numerical codes. The decoder accepts every natural number.
    Round trips are from objects to numbers and back. -/
namespace Terminal.Cert
open Presentation Coding

def pack : List Nat → Nat
  | [] => 0
  | i :: r => pair i (pack r) + 1

private theorem tail_le (i j : Nat) : j ≤ pair i j := by
  induction i <;> rw [pair] <;> omega

private theorem smaller (n : Nat) : (unpair n).2 < n+1 := by
  have h := tail_le (unpair n).1 (unpair n).2
  rw [pair_unpair] at h
  omega

def unpack : Nat → List Nat
  | 0 => []
  | n+1 => (unpair n).1 :: unpack (unpair n).2
termination_by n => n
decreasing_by exact smaller _

theorem unpack_pack (r : List Nat) : unpack (pack r) = r := by
  induction r with
  | nil => rw [pack,unpack]
  | cons i r ih => rw [pack,unpack,unpair_pair]; exact congrArg (i :: ·) ih

theorem pack_unpack (n : Nat) : pack (unpack n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [unpack,pack]
    | succ n => rw [unpack,pack,ih _ (smaller n),pair_unpair]

/-- 0 joins two fixed terms. 1 joins patterns. 2 is a hole.
    Tokens 3 to 6 are K, S, I, Z. Names start at 7. -/
def push : Nat → List (Pattern 4) → List (Pattern 4)
  | 0, .fixed y :: .fixed x :: s => .fixed (x ◇ y) :: s
  | 1, q :: p :: s => .app p q :: s
  | 2, s => .hole :: s
  | i+3, s => .fixed (if h : i < 4 then .sym ⟨i,h⟩ else .param (i-4)) :: s
  | _, _ => []

def scan : List Nat → List (Pattern 4) → List (Pattern 4)
  | [], s => s
  | i :: r, s => scan r (push i s)

def emit : Term 4 → List Nat
  | .sym i => [i.val+3]
  | .param i => [i+7]
  | .app x y => emit x ++ emit y ++ [0]

def writePattern : Pattern 4 → List Nat
  | .fixed x => emit x
  | .hole => [2]
  | .app p q => writePattern p ++ writePattern q ++ [1]

theorem scan_emit (x : Term 4) (r : List Nat) (s : List (Pattern 4)) :
    scan (emit x ++ r) s = scan r (.fixed x :: s) := by
  induction x generalizing r s with
  | sym i =>
    change scan r (push (i.val+3) s) = _
    rw [push,dite_eq_left i.isLt]
  | param i =>
    change scan r (push (i+4+3) s) = _
    rw [push,dite_eq_right (by omega),Nat.add_sub_cancel]
  | app x y l h =>
    simp only [emit,List.append_assoc,l,h]
    rfl

theorem scan_write (p : Pattern 4) (r : List Nat) (s : List (Pattern 4)) :
    scan (writePattern p ++ r) s = scan r (p :: s) := by
  induction p generalizing r s with
  | fixed x => exact scan_emit x r s
  | hole => rfl
  | app p q l h =>
    simp only [writePattern,List.append_assoc,l,h]
    rfl

def term (n : Nat) : Term 4 :=
  match scan (unpack n) [] with
  | [.fixed x] => x
  | _ => .sym 0

def pattern (n : Nat) : Pattern 4 :=
  match scan (unpack n) [] with
  | [p] => p
  | _ => .hole

def candidate (n : Nat) : Term 4 × Pattern 4 :=
  match scan (unpack n) [] with
  | [p,.fixed x] => (x,p)
  | _ => (.sym 0,.hole)

def encode (x : Term 4) := pack (emit x)
def encodePat (p : Pattern 4) := pack (writePattern p)
def encodePair (x : Term 4) (p : Pattern 4) := pack (emit x ++ writePattern p)

theorem term_encode (x : Term 4) : term (encode x) = x := by
  have h := scan_emit x [] []
  rw [List.append_nil] at h
  simp only [term,encode,unpack_pack,h,scan]

theorem pattern_encode (p : Pattern 4) : pattern (encodePat p) = p := by
  have h := scan_write p [] []
  rw [List.append_nil] at h
  simp only [pattern,encodePat,unpack_pack,h,scan]

theorem candidate_encode (x : Term 4) (p : Pattern 4) :
    candidate (encodePair x p) = (x,p) := by
  have h := scan_write p [] [.fixed x]
  rw [List.append_nil] at h
  simp only [candidate,encodePair,unpack_pack,scan_emit,h,scan]

theorem emit_eq (x y : Term 4) : decide (emit x = emit y) = true ↔ x = y := by
  rw [decide_eq_true_iff]
  constructor
  · intro e
    have a : encode x = encode y := congrArg pack e
    simpa only [term_encode] using congrArg term a
  · exact fun e => congrArg emit e

def closed : Term 4 → Bool
  | .sym _ => true
  | .param _ => false
  | .app x y => closed x && closed y

theorem closed_iff (x : Term 4) : closed x = true ↔ x.Closed := by
  induction x <;> simp_all only [closed,Tree.Closed,Bool.and_eq_true,
    Bool.false_eq_true,iff_self]

end Terminal.Cert
