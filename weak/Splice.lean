import UnaryChoice

/-! Run a search or stop with a fixed term applied to the current output.
    The result of stopping need never compute a value. -/
namespace Presentation.Choice.Splice
open WeakCL T Four Machine

variable {R : System 4} {b r a x y : T}

/-- A single open test with finite derivations. All symbols in b,r
    are constants, including the fourth letter. -/
def Exit (R : System 4) (b r : T) :=
  Path R (put b ◇ .param 0) (.param 0) ∧ Path R (put b ◇ .param 0) (put r)

private theorem args {m : Nat} (f : Nat → Term 4) (t : Term 4) (xs : Fin m → Term 4) :
    subst f (applyAll Tree.app t xs) = applyAll Tree.app (subst f t) (fun j => subst f (xs j)) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [applyAll,subst,ih,applyAll]

private theorem body {m : Nat} (f : Nat → Term 4) (xs : Fin m → Term 4) (t : Tree 4 (Fin m)) :
    subst f (subst xs t) = subst (fun j => subst f (xs j)) t := by
  induction t with
  | app _ _ l h => simp only [subst,l,h]
  | _ => rfl

theorem specialize {t u : Term 4} (e : Path R t u) (f : Nat → Term 4) :
    Path R (subst f t) (subst f u) := by
  apply e.map
  intro a d s
  induction s with
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | fire j xs h =>
    rw [args,body]
    exact .fire j (fun i => subst f (xs i)) h

def Ordinary (R : System 4) := ∀ {x y : T}, Red x y → Path R (put x) (put y)

theorem ordinaryGate (m : T) : Ordinary (gate m) :=
  fun h => putPath (Inert.ordinary h)

theorem ordinaryUnary (m : T) : Ordinary (Unary.system m) := by
  intro x y h
  apply Star.map (R := WeakCL.Step true) (Q := Step (Unary.system m)) h put
  intro f g e
  induction e with
  | @k a b =>
    let σ : Fin 2 → Term 4 := Fin.cases (put b) (fun _ => put a)
    exact .fire (R := Unary.system m) 0 σ (r := kBody) (.head _)
  | @s a b c =>
    let σ : Fin 3 → Term 4 := Fin.cases (put c) (Fin.cases (put b) (fun _ => put a))
    exact .fire (R := Unary.system m) 1 σ (r := sBody) (.head _)
  | @i a => exact .fire (R := Unary.system m) 2 (fun _ => put a) (r := iBody) (.head _)
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

/-- Work on ordinary SKI trees with variable zero representing Z.
    This auxiliary relation needs only the displayed rules. -/
inductive Search (b r : T) : T → T → Prop
  | run (k) : Search b r (b ⬝ k) k
  | stop (k) : Search b r (b ⬝ k) r
  | ski {x y : T} : Red x y → Search b r x y
  | trans {x y z : T} : Search b r x y → Search b r y z → Search b r x z
  | left {x y : T} : Search b r x y → (a : T) → Search b r (x ⬝ a) (y ⬝ a)

theorem Search.sound (h : Search b r x y) (o : Ordinary R) (e : Exit R b r) :
    Path R (put x) (put y) := by
  induction h with
  | run k =>
    have p := specialize e.1 (fun _ => put k)
    simp only [subst,subst_put] at p
    exact p
  | stop k =>
    have p := specialize e.2 (fun _ => put k)
    simp only [subst,subst_put] at p
    exact p
  | ski s => exact o s
  | trans _ _ l h => exact l.trans h
  | left _ _ l => exact pair l .refl

/- Church folds over all trees of depth at most n. -/
def leaves : E 2 :=
  v 1 ◆ .lit K ◆ (v 1 ◆ .lit S ◆ (v 1 ◆ .lit I ◆ (v 1 ◆ .lit Z ◆ v 0)))
def inner : E 4 := v 3 ◆ (v 2 ◆ v 1) ◆ v 0
def outer : E 4 := v 3 ◆ (.lit (lam inner) ◆ v 2 ◆ v 1) ◆ v 0
def grow : E 3 := v 2 ◆ v 1 ◆ (v 2 ◆ (.lit (lam outer) ◆ v 2 ◆ v 1) ◆ v 0)

def level : Nat → T
  | 0 => lam leaves
  | n+1 => lam grow ⬝ level n

def Skip (b r c : T) := ∀ t k, Search b r (c ⬝ t ⬝ k) k
def Found (b r : T) (n : Nat) (t : T) :=
  ∀ c, Skip b r c → ∀ k, ∃ u, Search b r (level n ⬝ c ⬝ k) (c ⬝ t ⬝ u)

variable {c : T} {n : Nat}

theorem inside (s : Skip b r c) (a : T) : Skip b r (lam inner ⬝ c ⬝ a) :=
  fun t k => (Search.ski (fire inner (x4 c a t k))).trans (s (a ⬝ t) k)

theorem outside (p : ∀ c, Skip b r c → ∀ k, Search b r (level n ⬝ c ⬝ k) k)
    (s : Skip b r c) : Skip b r (lam outer ⬝ level n ⬝ c) :=
  fun t k => (Search.ski (fire outer (x4 (level n) c t k))).trans (p _ (inside s t) k)

theorem skip (n : Nat) : ∀ c, Skip b r c → ∀ k, Search b r (level n ⬝ c ⬝ k) k := by
  induction n with
  | zero =>
    intro c s k
    exact (Search.ski (fire leaves (x2 c k))).trans
      ((s K _).trans ((s S _).trans ((s I _).trans (s Z k))))
  | succ n ih =>
    intro c s k
    exact (Search.ski (fire grow (x3 (level n) c k))).trans
      ((ih c s _).trans (ih _ (outside ih s) k))

theorem Found.next (h : Found b r n x) : Found b r (n+1) x := by
  intro c s k
  obtain ⟨u,p⟩ := h c s (level n ⬝ (lam outer ⬝ level n ⬝ c) ⬝ k)
  exact ⟨u,(Search.ski (fire grow (x3 (level n) c k))).trans p⟩

theorem Found.later {m : Nat} (h : Found b r n x) (e : n ≤ m) : Found b r m x := by
  induction e with
  | refl => exact h
  | step _ ih => exact ih.next

theorem Found.pair (h : Found b r n x) (g : Found b r n y) : Found b r (n+1) (x ⬝ y) := by
  intro c s k
  obtain ⟨u,p⟩ := h _ (outside (skip n) s) k
  obtain ⟨w,q⟩ := g _ (inside s x) u
  refine ⟨w,(Search.ski (fire grow (x3 (level n) c k))).trans ((skip n c s _).trans ?_)⟩
  exact p.trans ((Search.ski (fire outer (x4 (level n) c x u))).trans
      (q.trans (.ski (fire inner (x4 c x y w)))))

theorem allTrees (b r : T) (t : Term 4) (d : t.Closed) : ∃ n, Found b r n (view t) := by
  induction t with
  | param => cases d
  | app _ _ f g =>
    obtain ⟨i,h⟩ := f d.1
    obtain ⟨j,p⟩ := g d.2
    exact ⟨max i j + 1,(h.later (Nat.le_max_left i j)).pair (p.later (Nat.le_max_right i j))⟩
  | sym j =>
    refine ⟨0,?_⟩
    intro c s k
    have h := Search.ski (b := b) (r := r) (fire leaves (x2 c k))
    cases j using Fin.cases with
    | zero => exact ⟨_,h⟩
    | succ j =>
      have p := h.trans (s K _)
      cases j using Fin.cases with
      | zero => exact ⟨_,p⟩
      | succ j =>
        have q := p.trans (s S _)
        cases j using Fin.cases with
        | zero => exact ⟨_,q⟩
        | succ j =>
          have e : j = 0 := Subsingleton.elim ..
          cases e
          exact ⟨_,q.trans (s I _)⟩

def call (b : T) : E 2 := .lit b ◆ (.lit K ◆ v 0) ◆ v 1
def driver (b : T) : E 2 :=
  v 0 ◆ .lit (lam (call b)) ◆ (v 1 ◆ v 1 ◆ (.lit (lam grow) ◆ v 0))
def start (b : T) (n : Nat) := lam (driver b) ⬝ lam (driver b) ⬝ level n

theorem more (b r : T) : Skip b r (lam (call b)) := by
  intro t k
  exact (Search.ski (fire (call b) (x2 t k))).trans
    (((Search.run (K ⬝ k)).left t).trans (.ski (.single .k)))

theorem unfoldStart (b : T) (n : Nat) :
    Red (start b n) (level n ⬝ lam (call b) ⬝ start b (n+1)) :=
  fire (driver b) (x2 (lam (driver b)) (level n))

theorem stage (b r : T) (n : Nat) :
    Search b r (start b 0) (level n ⬝ lam (call b) ⬝ start b (n+1)) := by
  induction n with
  | zero => exact .ski (unfoldStart b 0)
  | succ n ih => exact ih.trans ((skip n _ (more b r) _).trans (.ski (unfoldStart b (n+1))))

theorem generate (o : Ordinary R) (e : Exit R b r) (t : Term 4) (d : t.Closed) :
    Path R (put (start b 0)) (put r ◇ t) := by
  obtain ⟨n,h⟩ := allTrees b r t d
  obtain ⟨u,g⟩ := h _ (more b r) (start b (n+1))
  have p := (stage b r n).trans (g.trans ((Search.ski (fire (call b) (x2 (view t) u))).trans
    ((Search.stop (K ⬝ u)).left (view t))))
  have q := p.sound o e
  rw [put,put_view t d] at q
  exact q

theorem admits (o : Ordinary R) (e : Exit R b r) (s : Bool) : Admits R s :=
  ⟨put (start b 0),.app (.fixed (put r)) .hole,Nat.zero_lt_one,fun _ => rfl,generate o e⟩

end Presentation.Choice.Splice
