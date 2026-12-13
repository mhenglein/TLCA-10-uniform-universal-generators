import RowPrint
import RowCost

/-! Translate the displayed rules into the finite list-of-bodies format.
    The last parameter has index zero. The alphabet includes all helpers. -/
namespace Signal
open WeakCL Key
open Presentation (applyAll Term)
open scoped Presentation
variable {n : Nat} {p : Program n} {α : Type}

def encode : Key n → Fin (n+15)
  | .mark => ⟨0,by omega⟩
  | .box => ⟨1,by omega⟩
  | .frame => ⟨2,by omega⟩
  | .unit => ⟨3,by omega⟩
  | .emit => ⟨4,by omega⟩
  | .choose => ⟨5,by omega⟩
  | .pay => ⟨6,by omega⟩
  | .endPay => ⟨7,by omega⟩
  | .nil => ⟨8,by omega⟩
  | .bit false => ⟨9,by omega⟩
  | .bit true => ⟨10,by omega⟩
  | .cell => ⟨11,by omega⟩
  | .merge => ⟨12,by omega⟩
  | .take => ⟨13,by omega⟩
  | .top => ⟨14,by omega⟩
  | .state q => ⟨q.val+15,by omega⟩

private def cons {m : Nat} (a : Key n) (f : Fin m → Key n) : Fin (m+1) → Key n :=
  Fin.cases a f

def decode : Fin (n+15) → Key n :=
  cons mark <| cons box <| cons frame <| cons Key.unit <|
  cons emit <| cons choose <| cons pay <| cons endPay <|
  cons Key.nil <| cons (bit false) <| cons (bit true) <|
  cons cell <| cons merge <| cons Key.take <| cons top state

theorem decode_encode (a : Key n) : decode (encode a) = a := by
  cases a with
  | bit b => cases b <;> rfl
  | _ => rfl

theorem encode_decode (i : Fin (n+15)) : encode (decode i) = i := by
  revert i
  repeat' first | (intro; rfl) | (apply Fin.cases; · rfl)

def write : Tree n α → Presentation.Tree (n+15) α
  | .sym a => .sym (encode a)
  | .var i => .param i
  | .app a b => .app (write a) (write b)

def read : Presentation.Tree (n+15) α → Tree n α
  | .sym i => ♯(decode i)
  | .param i => .var i
  | .app a b => read a ⋄ read b

theorem read_write (x : Tree n α) : read (write x) = x := by
  induction x <;> simp_all only [read,write,decode_encode]

theorem write_read (x : Presentation.Tree (n+15) α) : write (read x) = x := by
  induction x <;> simp_all only [read,write,encode_decode]

theorem readClosed (x : Term (n+15)) (h : x.Closed) : Closed (read x) := by
  induction x with
  | sym => trivial
  | param => cases h
  | app a b f g => exact ⟨f h.1,g h.2⟩

abbrev arity : Key n → Nat
  | .endPay | .mark | .frame | .unit | .box => 1
  | .emit | .choose | .pay | .merge | .top => 2
  | .cell | .take | .nil | .state _ => 3
  | .bit _ => 4

def letters (n : Nat) : List (Key n) := (List.finRange (n+15)).map decode

theorem listed (a : Key n) : a ∈ letters n :=
  List.mem_map.mpr ⟨encode a,List.mem_finRange _,decode_encode a⟩

private def leaf (a : Key n) : Tree n (Fin 2) :=
  ♯emit ⋄ (♯pay ⋄ .var 1) ⋄ (♯cell ⋄ ♯a ⋄ .var 0)

def bodies (p : Program n) : (a : Key n) → List (Tree n (Fin (arity a)))
  | .mark | .frame | .unit | .box => []
  | .emit =>
    (♯emit ⋄ (♯pay ⋄ .var 1) ⋄ (.var 0 ⋄ ♯merge)) ::
    (♯box ⋄ (♯choose ⋄ .var 1 ⋄ ♯Key.nil) ⋄ (.var 0 ⋄ ♯top)) ::
    (letters n).map leaf
  | .choose =>
    [♯frame ⋄ (♯choose ⋄ .var 1 ⋄ (♯(bit false) ⋄ .var 0)),
     ♯(state p.start) ⋄ .var 0 ⋄ ♯Key.nil ⋄ .var 1]
  | .pay => [.var 0 ⋄ .var 1]
  | .endPay => [♯Key.unit]
  | .nil => [.var 2]
  | .bit false => [.var 1 ⋄ .var 3]
  | .bit true => [.var 0 ⋄ .var 3]
  | .state q => [execute (p.code q) (.var 2) (.var 1) (.var 0)]
  | .cell => [.var 0 ⋄ .var 2 ⋄ .var 1]
  | .merge => [.var 0 ⋄ (♯Key.take ⋄ .var 1)]
  | .take => [♯cell ⋄ (.var 1 ⋄ .var 2) ⋄ .var 0]
  | .top => [.var 1]

abbrev table (p : Program n) : Presentation.Choice.System (n+15) :=
  ⟨fun j => arity (decode j),fun j => (bodies p (decode j)).map write⟩

def instantiate (xs : α → T n) : Tree n α → T n
  | .sym a => ♯a
  | .var i => xs i
  | .app a b => instantiate xs a ⋄ instantiate xs b

theorem readSubst (xs : α → Term (n+15)) (r : Tree n α) :
    read (Presentation.subst xs (write r)) = instantiate (fun i => read (xs i)) r := by
  induction r <;> simp_all only [write,read,Presentation.subst,instantiate,decode_encode]

theorem substZeros (xs : α → T n) (d : Nat) (t : Tree n α) :
    instantiate xs (zeros d t) = zeros d (instantiate xs t) := by
  induction d with
  | zero => rfl
  | succ d ih => rw [zeros,instantiate,ih]; rfl

theorem runBody (p : Program n) (q : Fin n) (xs : Fin 3 → T n) :
    instantiate xs (execute (p.code q) (.var 2) (.var 1) (.var 0)) =
      execute (p.code q) (xs 2) (xs 1) (xs 0) := by
  cases p.code q with
  | pad k j => simp only [execute,instantiate,substZeros]
  | _ => rfl

theorem fromBody (a : Key n) (xs : Fin (arity a) → T n)
    {r : Tree n (Fin (arity a))} (h : r ∈ bodies p a) :
    Step p (applyAll Tree.app (♯a) xs) (instantiate xs r) := by
  cases a with
  | mark | frame | unit | box => cases h
  | emit =>
    rcases List.mem_cons.mp h with rfl | h
    · exact .build
    rcases List.mem_cons.mp h with rfl | h
    · exact .finish
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp h
    exact .print a
  | choose =>
    rcases List.mem_cons.mp h with rfl | h
    · exact .inc
    obtain rfl := List.mem_singleton.mp h
    exact .beginRun
  | state q =>
    obtain rfl := List.mem_singleton.mp h
    rw [runBody]; exact .run
  | bit b =>
    cases b
    · obtain rfl := List.mem_singleton.mp h
      exact .zero
    · obtain rfl := List.mem_singleton.mp h
      exact .one
  | pay => obtain rfl := List.mem_singleton.mp h; exact .more
  | endPay => obtain rfl := List.mem_singleton.mp h; exact .done
  | nil => obtain rfl := List.mem_singleton.mp h; exact .empty
  | cell => obtain rfl := List.mem_singleton.mp h; exact .pop
  | merge => obtain rfl := List.mem_singleton.mp h; exact .join1
  | take => obtain rfl := List.mem_singleton.mp h; exact .join2
  | top => obtain rfl := List.mem_singleton.mp h; exact .first

theorem fromStep {x y : Term (n+15)} (h : Presentation.Choice.Step (table p) x y) :
    Step p (read x) (read y) := by
  induction h with
  | fire j xs h =>
    obtain ⟨r,mem,rfl⟩ := List.mem_map.mp h
    rw [Presentation.mapAll read Presentation.Tree.app Tree.app (fun _ _ => rfl),readSubst]
    exact fromBody _ _ mem
  | left _ h => exact .left h
  | right _ h => exact .right h

theorem fromPath {x y : Term (n+15)} (h : Presentation.Choice.Path (table p) x y) :
    Path p (read x) (read y) := h.map read fromStep

private theorem writeSubst (xs : α → T n) (r : Tree n α) :
    write (instantiate xs r) = Presentation.subst (fun i => write (xs i)) (write r) := by
  induction r <;> simp_all only [write,Presentation.subst,instantiate]

private theorem contractAt (a : Key n) (j : Fin (n+15)) (e : decode j = a)
    (xs : Fin (arity a) → T n) {r : Tree n (Fin (arity a))} (h : r ∈ bodies p a) :
    Presentation.Choice.Step (table p) (write (applyAll Tree.app (♯a) xs))
      (write (instantiate xs r)) := by
  subst a
  rw [Presentation.mapAll write Tree.app Presentation.Tree.app (fun _ _ => rfl),writeSubst,
    write,encode_decode]
  exact .fire j _ (List.mem_map.mpr ⟨r,h,rfl⟩)

theorem contract (a : Key n) (xs : Fin (arity a) → T n)
    {r : Tree n (Fin (arity a))} (h : r ∈ bodies p a) :
    Presentation.Choice.Step (table p) (write (applyAll Tree.app (♯a) xs))
      (write (instantiate xs r)) :=
  contractAt a _ (decode_encode a) xs h

private def two (x y : T n) : Fin 2 → T n := Fin.cases y (fun _ => x)
private def three (x y z : T n) : Fin 3 → T n := Fin.cases z (two x y)
private def four (x y z w : T n) : Fin 4 → T n := Fin.cases w (three x y z)

private theorem firstBody (a : Key n) (xs : Fin (arity a) → T n)
    {r : Tree n (Fin (arity a))} {rs} (e : bodies p a = r::rs) :
    Presentation.Choice.Step (table p) (write (applyAll Tree.app (♯a) xs))
      (write (instantiate xs r)) :=
  contract a xs (by rw [e]; exact .head _)

theorem toStep {x y : T n} (h : Step p x y) :
    Presentation.Choice.Step (table p) (write x) (write y) := by
  induction h with
  | @print w y a =>
    exact contract emit (two w y) (r := leaf a)
      (.tail _ (.tail _ (List.mem_map.mpr ⟨a,listed a,rfl⟩)))
  | @build w y => exact firstBody emit (two w y) rfl
  | @finish w y => exact contract emit (two w y) (.tail _ (.head _))
  | @inc w i => exact firstBody choose (two w i) rfl
  | @beginRun w i => exact contract choose (two w i) (.tail _ (.head _))
  | @more w f => exact firstBody pay (two w f) rfl
  | @done f => exact firstBody endPay (fun _ => f) rfl
  | @empty e f t => exact firstBody Key.nil (three e f t) rfl
  | @zero r e f t => exact firstBody (bit false) (four r e f t) rfl
  | @one r e f t => exact firstBody (bit true) (four r e f t) rfl
  | @run q r l w =>
    have s := firstBody (p := p) (state q) (three r l w)
      (r := execute (p.code q) (.var 2) (.var 1) (.var 0)) (rs := []) rfl
    rw [runBody] at s
    exact s
  | @pop x y f => exact firstBody cell (three x y f) rfl
  | @join1 a y => exact firstBody merge (two a y) rfl
  | @join2 a b y => exact firstBody Key.take (three a b y) rfl
  | @first x y => exact firstBody top (two x y) rfl
  | left _ h => exact .left h
  | right _ h => exact .right h

theorem toPath {x y : T n} (h : Path p x y) :
    Presentation.Choice.Path (table p) (write x) (write y) := h.map write toStep

end Signal
