import TerminalMonitor
import TerminalPositive

/-! An output version of the existing two-stack machine. The halt bit is
    ignored. The result is the second stack, with no condition on the first.
    All computations needed by the reduction are finite forward runs. -/
namespace Terminal
open WeakCL T Presentation Presentation.Choice Four
open Machine (Digit Word Cmd Program E v lam fire x2 x3 x4 pack tag feed)

namespace Output

variable {m : Nat}

inductive Returns (p : Program m) : Fin m → Word → Word → Word → Prop where
  | halt {i l r b} : p i = .halt b → Returns p i l r r
  | swap {i j l r u} : p i = .swap j → Returns p j r l u → Returns p i l r u
  | push {i j a l r u} : p i = .push a j → Returns p j l (a::r) u → Returns p i l r u
  | nil {i j l u next} : p i = .pop j next → Returns p j l [] u → Returns p i l [] u
  | cons {i j a l r u next} : p i = .pop j next → Returns p (next a) l r u →
      Returns p i l (a::r) u

structure Code where
  count : Nat
  program : Program count
  start : Fin count

def Realizes (A : Code) (g : Nat → Nat) :=
  ∀ n, Returns A.program A.start [] (List.replicate n 0) (List.replicate (g n) 0)

private def inst (c : Cmd m) : E 3 :=
  match c with
  | .halt _ => v 0
  | _ => Machine.instruction c

private def entry (p : Program m) (i : Fin m) := lam (inst (p i))
private def fetchBody (p : Program m) : E 2 := .lit (feed (entry p)) ◆ v 0 ◆ v 1
private def self (p : Program m) := lam (fetchBody p)
private def call (p : Program m) (i : Fin m) := self p ⬝ self p ⬝ tag i ⬝ pack []
private def config (p : Program m) (i : Fin m) (l r : Word) :=
  self p ⬝ self p ⬝ tag i ⬝ pack l ⬝ pack r

private theorem pureEntry (p : Program m) (i : Fin m) : (entry p i).Closed true := by
  have h := Machine.entry_closed p i
  unfold entry
  unfold Machine.entry at h
  generalize p i = c at h ⊢
  cases c <;> first | exact h | exact Machine.lam_closed (m := 3) (v 0) trivial

private theorem pureCall (p : Program m) (i : Fin m) : (call p i).Closed true := by
  have g : (self p).Closed true :=
    Machine.lam_closed _ ⟨⟨Machine.feed_closed _ (pureEntry p),trivial⟩,trivial⟩
  exact ⟨⟨⟨g,g⟩,Machine.tag_closed i⟩,Machine.pack_closed []⟩

variable {p : Program m} {i : Fin m} {l r u : Word}

private theorem fetch {c : Cmd m} (e : p i = c) (l r : Word) :
    Red (config p i l r)
      (eval (Sum.elim (x3 (self p) (pack l) (pack r)) Empty.elim) (inst c)) := by
  subst c
  have d : Red (self p ⬝ self p ⬝ tag i) (entry p i ⬝ self p) :=
    (fire (fetchBody p) (x2 (self p) (tag i))).trans ((Machine.lookup (entry p) i).left _)
  exact ((d.left _).left _).trans (fire (inst (p i)) (x3 (self p) (pack l) (pack r)))

theorem execute (run : Returns p i l r u) : Red (config p i l r) (pack u) := by
  induction run with
  | halt h => exact fetch h _ _
  | swap h _ ih => exact (fetch h _ _).trans ih
  | push h _ ih => exact (fetch h _ _).trans ih
  | @nil i j l u next h _ ih =>
    apply (fetch h l []).trans
    have e := Machine.empty_case (lam (Machine.onNil j)) (lam (Machine.onCons next))
    apply ((e.left (self p)).left (pack l)).trans
    exact (fire (Machine.onNil j) (x2 (self p) (pack l))).trans ih
  | @cons i j a l r u next h _ ih =>
    apply (fetch h l (a::r)).trans
    have e := Machine.cons_case (lam (Machine.onNil j)) (lam (Machine.onCons next)) a r
    apply ((e.left (self p)).left (pack l)).trans
    apply (fire (Machine.onCons next) (x4 (tag a) (pack r) (self p) (pack l))).trans
    exact ((((Machine.lookup (Machine.targets next) a).right (self p ⬝ self p)).left _).left _).trans ih

def compile (A : Code) := call A.program A.start

theorem compile_closed (A : Code) : (compile A).Closed true := pureCall _ _

theorem compile_run {A : Code} {g : Nat → Nat} (r : Realizes A g) (n : Nat) :
    Red (compile A ⬝ num n) (num (g n)) := execute (r n)

end Output

open Output (Code Realizes compile compile_closed compile_run)

private def nextFold (V : T) : E 3 := .lit V ◆ (v 0 ◆ v 0 ◆ v 1)
private def foldBody (V z : T) : E 2 :=
  v 0 ◆ (.lit K ◆ .lit z) ◆ .lit (lam (nextFold V)) ◆ v 1
def foldNum (V z : T) := lam (foldBody V z) ⬝ lam (foldBody V z)

theorem fold_closed {V z : T} (c : V.Closed true) (d : z.Closed true) :
    (foldNum V z).Closed true := by
  have n : (lam (nextFold V)).Closed true :=
    Machine.lam_closed _ ⟨c,⟨trivial,trivial⟩,trivial⟩
  have h := Machine.lam_closed (foldBody V z) ⟨⟨⟨trivial,trivial,d⟩,n⟩,trivial⟩
  exact ⟨h,h⟩

theorem fold_run (V z : T) (n : Nat) : Red (foldNum V z ⬝ num n) (iterate V z n) := by
  let f := lam (foldBody V z)
  let g := lam (nextFold V)
  have step (k : Nat) :
      Red (foldNum V z ⬝ num k) (num k ⬝ (K ⬝ z) ⬝ g ⬝ f) :=
    fire (foldBody V z) (x2 f (num k))
  induction n with
  | zero =>
    exact (step 0).trans (((Machine.empty_case _ _).left f).trans (.single .k))
  | succ n ih =>
    apply (step (n+1)).trans
    rw [← next_num]
    apply ((Machine.cons_case (K ⬝ z) g 0 (List.replicate n 0)).left f).trans
    exact (fire (nextFold V) (x3 (tag (0 : Digit)) (num n) f)).trans (ih.right V)

def after (a b : T) := S ⬝ (K ⬝ a) ⬝ b

theorem after_closed {a b : T} (c : a.Closed true) (d : b.Closed true) :
    (after a b).Closed true := ⟨⟨trivial,trivial,c⟩,d⟩

theorem after_run (a b x : T) : Red (after a b ⬝ x) (a ⬝ (b ⬝ x)) :=
  .cons .s (.single (.left .k))

def evaluator (A : Code) := after (foldNum K S) (compile A)

theorem evaluator_closed (A : Code) : (evaluator A).Closed true :=
  after_closed (fold_closed trivial trivial) (compile_closed A)

theorem fold_payload (n : Nat) : Red (foldNum K S ⬝ num n) (payload n) := by
  have tagEq (i : Nat) : iterate K S i = payload i := by
    induction i with
    | zero => rfl
    | succ _ ih => exact congrArg (K ⬝ ·) ih
  rw [← tagEq]
  exact fold_run _ _ _

theorem evaluator_run {A : Code} {g : Nat → Nat} (r : Realizes A g) :
    Computes (evaluator A) g :=
  fun n => (after_run _ _ _).trans (((compile_run r n).right _).trans (fold_payload _))

private theorem later (V : T) {a b : T} (r : Red a b) (n : Nat) :
    Red (iterate V a n) (iterate V b n) := by
  induction n with
  | zero => exact r
  | succ _ ih => exact ih.right V

private theorem positions {a b : T} (w : Carrier.Walk a b) :
    ∃ n, Red (iterate (lam Carrier.next) a n) b := by
  let V := lam Carrier.next
  have combine (n m : Nat) (t : T) :
      iterate V t (n+m) = iterate V (iterate V t n) m := by
    induction m with
    | zero => rfl
    | succ _ ih => exact congrArg (V ⬝ ·) ih
  induction w with
  | ski r => exact ⟨0,r⟩
  | skip t q => exact ⟨1,Carrier.nextCell t q⟩
  | trans _ _ l r =>
    obtain ⟨n,h⟩ := l
    obtain ⟨m,k⟩ := r
    refine ⟨n+m,?_⟩
    rw [combine]
    exact (later _ h m).trans k

/-- The decoder can use inert Z in the stream. It occurs in the witness pair and is absent from M. -/
def decoder (J : Code) :=
  after (lam Carrier.reader) (after (foldNum (lam Carrier.next) (Carrier.stream 0)) (compile J))

theorem decoder_run {J : Code} {col : Nat → Nat} (r : Realizes J col)
    (t : Term 4) (d : t.Closed) : ∃ k, ∀ n, col n = k → Red (decoder J ⬝ num n) (view t) := by
  obtain ⟨_,w⟩ := Carrier.cover t d
  obtain ⟨k,h⟩ := positions w
  refine ⟨k,?_⟩
  intro n g
  have f := (compile_run r n).right (foldNum (lam Carrier.next) (Carrier.stream 0))
  rw [g] at f
  have u := (after_run _ _ _).trans (f.trans ((fold_run _ _ k).trans h))
  exact (after_run _ _ _).trans ((Steps.right u _).trans (Carrier.readCell _ _))

end Terminal
