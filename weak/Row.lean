import Choice

/-! Binary stacks and pulses. An input is productive if finite runs
    from it have unbounded pulse counts. -/
namespace Signal
open WeakCL

inductive Cmd (n : Nat) where
  | swap (q : Fin n)
  | push (a : Bool) (q : Fin n)
  | pad (length : Nat) (q : Fin n)
  | pop (empty zero one : Fin n)
  | pulse (q : Fin n)

structure Program (n : Nat) where
  start : Fin n
  code : Fin n → Cmd n

abbrev Word := List Bool

structure Config (n : Nat) where
  q : Fin n
  r : Word
  l : Word

variable {n : Nat} {p : Program n}

def move : Cmd n → Word → Word → Config n
  | .swap j, r, l => ⟨j,l,r⟩
  | .push a j, r, l => ⟨j,a::r,l⟩
  | .pad k j, r, l => ⟨j,List.replicate k false ++ r,l⟩
  | .pop e _ _, [], l => ⟨e,[],l⟩
  | .pop _ f _, false::r, l => ⟨f,r,l⟩
  | .pop _ _ t, true::r, l => ⟨t,r,l⟩
  | .pulse j, r, l => ⟨j,r,l⟩

def hits : Cmd n → Nat
  | .pulse _ => 1
  | _ => 0

def initial (p : Program n) (i : Nat) : Config n :=
  ⟨p.start, List.replicate i false, []⟩

inductive Run (p : Program n) : Config n → Nat → Config n → Prop
  | stop {c} : Run p c 0 c
  | go {q r l k d} {op : Cmd n} :
      p.code q = op → Run p (move op r l) k d →
      Run p ⟨q,r,l⟩ (hits op + k) d

def Productive (p : Program n) (i : Nat) :=
  ∀ b, ∃ k d, b < k ∧ Run p (initial p i) k d

def Good (p : Program n) := ∃ i, Productive p i

def Bounded (p : Program n) (c : Config n) (b : Nat) :=
  ∀ k d, Run p c k d → k ≤ b

theorem smaller {b q r l} {op : Cmd n} (h : Bounded p ⟨q,r,l⟩ b) (e : p.code q = op) :
    hits op ≤ b ∧ Bounded p (move op r l) (b - hits op) := by
  constructor
  · exact h _ _ (.go e .stop)
  · intro j d u
    have := h _ _ (.go e u)
    omega

theorem uniform_bound (bad : ¬ Good p) (K : Nat) :
    ∃ M, ∀ i ≤ K, Bounded p (initial p i) M := by
  have each (i : Nat) : ∃ b, Bounded p (initial p i) b := by
    apply Classical.byContradiction
    intro h
    apply bad
    refine ⟨i,fun b => ?_⟩
    exact Classical.byContradiction fun z => h ⟨b,fun k d u =>
      Nat.le_of_not_gt fun e => z ⟨k,d,e,u⟩⟩
  induction K with
  | zero =>
    obtain ⟨b,h⟩ := each 0
    exact ⟨b,fun i e => by rw [Nat.eq_zero_of_le_zero e]; exact h⟩
  | succ K ih =>
    obtain ⟨b,h⟩ := ih
    obtain ⟨a,f⟩ := each (K+1)
    refine ⟨max b a,fun i e j d r => ?_⟩
    by_cases t : i = K+1
    · subst i; exact Nat.le_trans (f _ _ r) (Nat.le_max_right ..)
    · exact Nat.le_trans (h i (by omega) _ _ r) (Nat.le_max_left ..)

/-- Only the printer can introduce a new mark. All helpers are printable. -/
inductive Key (n : Nat) where
  | mark | box | frame | unit
  | emit | choose | pay | endPay
  | nil | bit (b : Bool) | state (q : Fin n)
  | cell | merge | take | top

inductive Tree (n : Nat) (α : Type) where
  | sym (a : Key n)
  | var (i : α)
  | app (f x : Tree n α)

abbrev T (n : Nat) := Tree n Nat
scoped infixl:70 " ⋄ " => Tree.app
scoped prefix:max "♯" => Tree.sym
open Key

/-- A finite macro expanding to k applications of the zero constructor. -/
def zeros {α : Type} : Nat → Tree n α → Tree n α
  | 0, r => r
  | k+1, r => ♯(bit false) ⋄ zeros k r

def execute {α : Type} (op : Cmd n) (r l w : Tree n α) : Tree n α :=
  match op with
  | .swap j => ♯(state j) ⋄ l ⋄ r ⋄ w
  | .push a j => ♯(state j) ⋄ (♯(bit a) ⋄ r) ⋄ l ⋄ w
  | .pad k j => ♯(state j) ⋄ zeros k r ⋄ l ⋄ w
  | .pop e f t => r ⋄ (♯(state e) ⋄ ♯Key.nil) ⋄ ♯(state f) ⋄ ♯(state t) ⋄ l ⋄ w
  | .pulse j => w ⋄ (♯(state j) ⋄ r ⋄ l)

inductive Step (p : Program n) : T n → T n → Prop
  | print {w y} (a : Key n) : Step p (♯emit ⋄ w ⋄ y) (♯emit ⋄ (♯pay ⋄ w) ⋄ (♯cell ⋄ ♯a ⋄ y))
  | build {w y} : Step p (♯emit ⋄ w ⋄ y) (♯emit ⋄ (♯pay ⋄ w) ⋄ (y ⋄ ♯merge))
  | finish {w y} : Step p (♯emit ⋄ w ⋄ y) (♯box ⋄ (♯choose ⋄ w ⋄ ♯Key.nil) ⋄ (y ⋄ ♯top))
  | inc {w i} : Step p (♯choose ⋄ w ⋄ i) (♯frame ⋄ (♯choose ⋄ w ⋄ (♯(bit false) ⋄ i)))
  | beginRun {w i} : Step p (♯choose ⋄ w ⋄ i) (♯(state p.start) ⋄ i ⋄ ♯Key.nil ⋄ w)
  | more {w f} : Step p (♯pay ⋄ w ⋄ f) (f ⋄ w)
  | done {f} : Step p (♯endPay ⋄ f) (♯Key.unit)
  | empty {e f t} : Step p (♯Key.nil ⋄ e ⋄ f ⋄ t) e
  | zero {r e f t} : Step p (♯(bit false) ⋄ r ⋄ e ⋄ f ⋄ t) (f ⋄ r)
  | one {r e f t} : Step p (♯(bit true) ⋄ r ⋄ e ⋄ f ⋄ t) (t ⋄ r)
  | run {q r l w} : Step p (♯(state q) ⋄ r ⋄ l ⋄ w) (execute (p.code q) r l w)
  | pop {x y f} : Step p (♯cell ⋄ x ⋄ y ⋄ f) (f ⋄ x ⋄ y)
  | join1 {a y} : Step p (♯merge ⋄ a ⋄ y) (y ⋄ (♯Key.take ⋄ a))
  | join2 {a b y} : Step p (♯Key.take ⋄ a ⋄ b ⋄ y) (♯cell ⋄ (b ⋄ a) ⋄ y)
  | first {x y} : Step p (♯top ⋄ x ⋄ y) x
  | left {a b x} : Step p a b → Step p (a ⋄ x) (b ⋄ x)
  | right {a b x} : Step p a b → Step p (x ⋄ a) (x ⋄ b)

abbrev Path (p : Program n) := Star (Step p)
variable {a b x y : T n}

theorem pair (u : Path p a b) (v : Path p x y) : Path p (a ⋄ x) (b ⋄ y) :=
  (u.map (· ⋄ x) (fun e => .left e)).trans (v.map (b ⋄ ·) (fun e => .right e))

def stack : Word → T n
  | [] => ♯Key.nil
  | a::l => ♯(bit a) ⋄ stack l

theorem zeros_stack (k : Nat) (r : Word) :
    zeros k (stack (n := n) r) = stack (List.replicate k false ++ r) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [zeros,ih,List.replicate_succ,List.cons_append,stack]

def machine (c : Config n) (w : T n) := ♯(state c.q) ⋄ stack c.r ⋄ stack c.l ⋄ w

def fuel : Nat → T n
  | 0 => ♯endPay
  | k+1 => ♯pay ⋄ fuel k

def wrap : Nat → T n → T n
  | 0, x => x
  | k+1, x => ♯frame ⋄ wrap k x

end Signal
