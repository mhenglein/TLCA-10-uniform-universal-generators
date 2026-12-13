import Machine

/-! Forward simulation of halting runs and the undecidability theorem. -/
namespace Presentation.Choice.Machine
open WeakCL T Four

variable {n : Nat} {p : Program n} {i j : Fin n} {l r : Word} {a : Digit} {b : Bool}

def answer : Bool → T
  | true => K
  | false => K ⬝ I

/-- Two continuations, receiving self and the untouched stack last. -/
def onNil (j : Fin n) : E 2 := v 1 ◆ v 1 ◆ .lit (tag j) ◆ v 0 ◆ .lit nil

def targets (next : Digit → Fin n) (a : Digit) := tag (next a)

def onCons (next : Digit → Fin n) : E 4 :=
  v 1 ◆ v 1 ◆ (.lit (feed (targets next)) ◆ v 3) ◆ v 0 ◆ v 2

/-- An instruction takes self, left and right. -/
def instruction : Cmd n → E 3
  | .halt b => .lit (answer b)
  | .swap j => v 2 ◆ v 2 ◆ .lit (tag j) ◆ v 0 ◆ v 1
  | .push a j => v 2 ◆ v 2 ◆ .lit (tag j) ◆ v 1 ◆ (.lit cons ◆ .lit (tag a) ◆ v 0)
  | .pop j next => v 0 ◆ .lit (lam (onNil j)) ◆ .lit (lam (onCons next)) ◆ v 2 ◆ v 1

def entry (p : Program n) (i : Fin n) := lam (instruction (p i))

theorem entry_closed (p : Program n) (i : Fin n) : (entry p i).Closed true := by
  apply lam_closed
  cases p i with
  | halt b => cases b with | true => trivial | false => exact ⟨trivial,rfl⟩
  | swap j => exact ⟨⟨⟨⟨trivial,trivial⟩,tag_closed j⟩,trivial⟩,trivial⟩
  | push a j =>
    have c : cons.Closed true := lam_closed _ ⟨⟨trivial,trivial⟩,trivial⟩
    exact ⟨⟨⟨⟨trivial,trivial⟩,tag_closed j⟩,trivial⟩,⟨c,tag_closed a⟩,trivial⟩
  | pop j next =>
    have z : pureE (onNil j) :=
      ⟨⟨⟨⟨trivial,trivial⟩,tag_closed j⟩,trivial⟩,pack_closed []⟩
    have f : pureE (onCons next) :=
      ⟨⟨⟨⟨trivial,trivial⟩,feed_closed (targets next) (fun _ => tag_closed _),trivial⟩,
        trivial⟩,trivial⟩
    exact ⟨⟨⟨⟨trivial,lam_closed _ z⟩,lam_closed _ f⟩,trivial⟩,trivial⟩

def dispatch (p : Program n) : E 2 := .lit (feed (entry p)) ◆ v 0 ◆ v 1
def runner (p : Program n) := lam (dispatch p)
def start (p : Program n) (i : Fin n) := runner p ⬝ runner p ⬝ tag i ⬝ pack []
def state (p : Program n) (i : Fin n) (l r : Word) :=
  runner p ⬝ runner p ⬝ tag i ⬝ pack l ⬝ pack r

theorem start_closed (p : Program n) (i : Fin n) : (start p i).Closed true := by
  have h : (runner p).Closed true :=
    lam_closed _ ⟨⟨feed_closed _ (entry_closed p),trivial⟩,trivial⟩
  exact ⟨⟨⟨h,h⟩,tag_closed i⟩,pack_closed []⟩

theorem fetch {c : Cmd n} (e : p i = c) (l r : Word) :
    Red (state p i l r)
      (eval (Sum.elim (x3 (runner p) (pack l) (pack r)) Empty.elim) (instruction c)) := by
  subst c
  have h : Red (runner p ⬝ runner p ⬝ tag i) (entry p i ⬝ runner p) :=
    (fire (dispatch p) (x2 (runner p) (tag i))).trans ((lookup (entry p) i).left _)
  exact ((h.left _).left _).trans
    (fire (instruction (p i)) (x3 (runner p) (pack l) (pack r)))

theorem simulate (run : Run p i l r b) : Red (state p i l r) (answer b) := by
  induction run with
  | halt h => exact fetch h _ _
  | swap h _ ih => exact (fetch h _ _).trans ih
  | push h _ ih => exact (fetch h _ _).trans ih
  | @nil i j l b next h _ ih =>
    apply (fetch h l []).trans
    have e := empty_case (lam (onNil j)) (lam (onCons next))
    apply ((e.left (runner p)).left (pack l)).trans
    exact (fire (onNil j) (x2 (runner p) (pack l))).trans ih
  | @cons i j a l r b next h _ ih =>
    apply (fetch h l (a::r)).trans
    have e := cons_case (lam (onNil j)) (lam (onCons next)) a r
    apply ((e.left (runner p)).left (pack l)).trans
    apply (fire (onCons next) (x4 (tag a) (pack r) (runner p) (pack l))).trans
    exact ((((lookup (targets next) a).right (runner p ⬝ runner p)).left _).left _).trans ih

/-- The inputs are closed SKI trees, serialized in prefix order. The
    test concerns the explicitly computed four-symbol system for each tree. -/
def Decides (p : Program n) (i : Fin n) (P : System 4 → Prop) :=
  ∀ t, t.Closed true →
    (P (instanceOf quoteWord t) → Run p i [] (word t) true) ∧
    (¬ P (instanceOf quoteWord t) → Run p i [] (word t) false)

theorem noSeparator (P : System 4 → Prop)
    (yes : ∀ m, Red m I → P (gate m))
    (no : ∀ m, m.Closed true → Shield.Dark m → ¬ P (gate m))
    (p : Program n) (i : Fin n) : ¬ Decides p i P := by
  intro h
  apply diagonal quoteWord (fun _ => pack_closed _) P yes no (start p i) (start_closed p i)
  intro t c
  exact ⟨fun hp => simulate ((h t c).1 hp),fun hn => simulate ((h t c).2 hn)⟩

theorem noMachine (s : Bool) (p : Program n) (i : Fin n) :
    ¬ Decides p i (fun R => Admits R s) :=
  noSeparator _ (fun _ r => positive r s) (fun _ c d => negative c d s) p i

end Presentation.Choice.Machine
