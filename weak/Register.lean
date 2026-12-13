import Silent
import Mixed

/-! A closed source with two independent uses of the same pending choice.
    Its output remains inside an application of the state program. -/
namespace Presentation.Choice.Register
open WeakCL T Four Machine Splice Response
open Carrier (Walk cell stream reader next readCell nextCell)

def store : E 3 := v 2 ◆ v 2 ◆ (v 0 ◆ v 1)
def clear : E 2 := v 1 ◆ v 1
def D := lam store ⬝ lam store
def A := D ⬝ I
def B := lam clear ⬝ lam clear

theorem update (s x : T) : Red (D ⬝ s ⬝ x) (D ⬝ (x ⬝ s)) :=
  fire store (x3 (lam store) s x)

theorem reset (x : T) : Red (B ⬝ x) B := fire clear (x2 (lam clear) x)

theorem branches : A.Closed true ∧ B.Closed true := by
  have d := lam_closed store ⟨⟨trivial,trivial⟩,trivial,trivial⟩
  have h := lam_closed clear ⟨trivial,trivial⟩
  exact ⟨⟨⟨d,d⟩,rfl⟩,h,h⟩

def switch (e : T) := extra (extra I e) B

variable {e q u y : T} {R : System 4}

theorem closed (c : e.Closed true) : (switch e).Closed true :=
  extra_closed (extra_closed rfl c) branches.2

theorem select (e x : T) : Red (switch e ⬝ x) (x ⬝ e ⬝ B) :=
  (extra_red _ _ _).trans (((extra_red _ _ _).left _).trans
    (((show Red (I ⬝ x) x from .single (.i rfl)).left _).left _))

theorem left (e : T) : Red (switch e ⬝ K) e :=
  (select e _).trans (.single .k)

theorem right (e : T) : Red (switch e ⬝ (K ⬝ I)) B :=
  (select e _).trans (.cons (.left .k) (.single (.i rfl)))

def init := K ⬝ stream 0
def driver : E 2 :=
  .lit K ◆ (v 1 ◆ v 1 ◆ (v 0 ◆ .lit (lam next))) ◆ (v 0 ◆ .lit (lam reader))
def run := lam driver ⬝ lam driver
def source := run ⬝ (Z ⬝ init)

theorem unfoldRun (y : T) :
    Red (run ⬝ y) (K ⬝ (run ⬝ (y ⬝ lam next)) ⬝ (y ⬝ lam reader)) :=
  fire driver (x2 (lam driver) y)

/-- Supply the initializer in both branches, including in the unary system. -/
def Ready (R : System 4) (y q : T) :=
  Path R (put y) (put B) ∧ Path R (put y) (put (D ⬝ q))

theorem initial (h : Red e A) : Ready (Unary.system (switch e)) (Z ⬝ init) (stream 0) := by
  have choose {x a : T} (m : x ∈ alternatives (switch e)) (p : Red x a)
      (d : a.Closed true) :
      Path (Unary.system (switch e)) (put (Z ⬝ init)) (put (a ⬝ init)) := by
    apply Delay.openBox (t := put a) m
    · rwa [view_put d]
    · unfold Delay.Pure
      rwa [view_put d]
  have l := (left e).trans h
  have o : Ordinary (Unary.system (switch e)) := ordinaryUnary _
  exact ⟨(choose (.tail _ (.head _)) (right e) branches.2).trans (o (reset init)),
    (choose (.head _) l branches.1).trans
      (o ((update I init).trans ((show Red (init ⬝ I) (stream 0) from .single .k).right D)))⟩

def At (R : System 4) (q : T) :=
  ∃ y, Path R (put source) (put (run ⬝ y)) ∧ Ready R y q

theorem follow (o : Ordinary R) (w : Walk q u) : At R q → At R u := by
  induction w with
  | ski r =>
    rintro ⟨y,p,b,d⟩
    exact ⟨y,p,b,d.trans (o (r.right D))⟩
  | skip t q =>
    rintro ⟨y,p,b,d⟩
    have skip := (unfoldRun y).trans (.single .k)
    have adv := (update (lam cell ⬝ t ⬝ q) (lam next)).trans ((nextCell t q).right D)
    exact ⟨y ⬝ lam next,p.trans (o skip),
      (pair b .refl).trans (o (reset _)), (pair d .refl).trans (o adv)⟩
  | trans _ _ f g => exact fun r => g (f r)

theorem output (o : Ordinary R) (h : Ready R (Z ⬝ init) (stream 0))
    (t : Term 4) (c : t.Closed) :
    Path R (put source) (put (K ⬝ (run ⬝ B)) ◇ (put D ◇ t)) := by
  obtain ⟨u,w⟩ := Carrier.cover t c
  obtain ⟨y,p,b,d⟩ := follow o w ⟨_,.refl,h⟩
  have read := (update (lam cell ⬝ view t ⬝ u) (lam reader)).trans ((readCell (view t) u).right D)
  have showEntry := (pair d .refl).trans (o read)
  rw [put,put_view t c] at showEntry
  exact p.trans ((o (unfoldRun y)).trans
    (pair (pair .refl (pair .refl ((pair b .refl).trans (o (reset _))))) showEntry))

theorem generates (h : Red e A) (one : Bool) :
    Admits (Unary.system (switch e)) one :=
  ⟨put source,.app (.fixed (put (K ⬝ (run ⬝ B)))) (.app (.fixed (put D)) .hole),
   Nat.zero_lt_one,fun _ => rfl, output (ordinaryUnary _) (initial h)⟩

theorem excluded (c : e.Closed true) (d : Shield.Dark e) (one : Bool) :
    ¬ Admits (gate (switch e)) one := by
  have dead := d.pre (left e)
  have g := closed c
  apply Mixed.impossible (a := switch e ⬝ (K ⬝ I)) (blocks := [switch e ⬝ K])
  constructor
  · intro x m
    obtain rfl := List.mem_singleton.mp m
    exact ⟨⟨g,trivial⟩,dead⟩
  · intro x m
    simp only [alternatives,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact ⟨g,trivial⟩
    · exact ⟨g,trivial,rfl⟩
  · intro x m
    simp only [alternatives,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact .inr (.head _)
    · exact .inl .refl

theorem machine {n} (prog : Program n) (j : Fin n) (l r : Word) (one : Bool) :
    (Admits (gate (switch (parameter prog j l r ⬝ A))) one ↔ Halts prog j l r) ∧
    (Admits (Unary.system (switch (parameter prog j l r ⬝ A))) one ↔ Halts prog j l r) := by
  have pos (h : Halts prog j l r) := generates (((success h).left A).trans (.single (.i rfl))) one
  have neg (h : Admits (gate (switch (parameter prog j l r ⬝ A))) one) : Halts prog j l r :=
    Classical.byContradiction fun g => excluded (e := parameter prog j l r ⬝ A)
      ⟨parameter_closed ..,branches.1⟩ ((failure g).app A) one h
  exact ⟨⟨neg,fun h => Unary.included (pos h)⟩,⟨fun h => neg (Unary.included h),pos⟩⟩

theorem controls (one : Bool) :
    Path (Unary.system (switch A)) (put source) (put (K ⬝ (run ⬝ B) ⬝ (D ⬝ Z))) ∧
    Admits (gate (switch A)) one ∧ Admits (Unary.system (switch A)) one ∧
    ¬ Admits (gate (switch loop)) one ∧ ¬ Admits (Unary.system (switch loop)) one :=
  ⟨output (ordinaryUnary _) (initial .refl) (put Z) (put_closed Z),
    Unary.included (generates .refl one),generates .refl one,excluded loop_closed loop_dark one,
    fun g => excluded loop_closed loop_dark one (Unary.included g)⟩

/-- At an idle two-argument S the spine cannot become a variable. -/
theorem stuck {x a b : T} (r : Red (S ⬝ a ⬝ b) x) : ¬ Silent.exposed x := by
  generalize eq : S ⬝ a ⬝ b = t at r
  induction r generalizing a b with
  | refl => subst_vars; intro h; cases h
  | cons e _ ih =>
    cases eq
    cases e with
    | right => exact ih rfl
    | left g =>
      cases g with
      | left p => cases p
      | right => exact ih rfl

theorem noReply {x : T}
    (h : ∀ l : List T, ∃ a b, Red (l.foldl T.app x) (S ⬝ a ⬝ b)) : Silent.Safe x := by
  intro l t p f
  obtain ⟨_,_,r⟩ := h l
  obtain ⟨_,g,m⟩ := r.join p
  exact stuck g (f.red m)

theorem storeSafe (s : T) : Silent.Safe (D ⬝ s) := by
  apply noReply
  intro l
  induction l generalizing s with
  | nil => exact ⟨_,_,fire (bindOne store) (x2 (lam store) s)⟩
  | cons x l ih =>
    obtain ⟨_,_,r⟩ := ih (x ⬝ s)
    exact ⟨_,_,(Silent.liftArgs (update s x) l).trans r⟩

theorem resetSafe : Silent.Safe B := by
  apply noReply
  intro l
  induction l with
  | nil => exact ⟨_,_,fire (bindOne clear) (fun _ => lam clear)⟩
  | cons x l ih =>
    obtain ⟨_,_,r⟩ := ih
    exact ⟨_,_,(Silent.liftArgs (reset x) l).trans r⟩

theorem model (c : e.Closed true) (g : Red e A ∨ Shield.Dark e) :
    Silent.Model (alternatives (switch e)) B := by
  refine ⟨?_,?_,branches.2,reset⟩
  · intro x m
    simp only [alternatives,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · exact ⟨closed c,trivial⟩
    · exact ⟨closed c,trivial,rfl⟩
  · intro x m
    simp only [alternatives,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl
    · refine Silent.Safe.pre ?_ (left e)
      rcases g with h|d
      · exact (storeSafe I).pre h
      · exact Silent.ofDark d
    · exact resetSafe.pre (right e)

theorem outside (c : e.Closed true) (g : Red e A ∨ Shield.Dark e) :
    ¬ Carrier.Passes (gate (switch e)) ∧ ¬ Carrier.Passes (Unary.system (switch e)) := by
  have n := Silent.excludes (model c g)
  exact ⟨n,fun h => n ((Carrier.arities (closed c)).mpr h)⟩

/-- The two systems can generate despite failing even the weaker test. -/
theorem separation (one : Bool) :
    (Admits (gate (switch A)) one ∧ ¬ Carrier.Passes (gate (switch A))) ∧
    (Admits (Unary.system (switch A)) one ∧ ¬ Carrier.Passes (Unary.system (switch A))) := by
  have yes := generates (e := A) .refl one
  have no := outside branches.1 (.inl .refl)
  exact ⟨⟨Unary.included yes,no.1⟩,yes,no.2⟩

theorem machineOutside {n} (prog : Program n) (j : Fin n) (l r : Word) :
    ¬ Carrier.Passes (gate (switch (parameter prog j l r ⬝ A))) ∧
    ¬ Carrier.Passes (Unary.system (switch (parameter prog j l r ⬝ A))) := by
  apply outside (e := parameter prog j l r ⬝ A) ⟨parameter_closed ..,branches.1⟩
  by_cases h : Halts prog j l r
  · exact .inl (((success h).left A).trans (.single (.i rfl)))
  · exact .inr ((failure h).app A)

/-- It suffices to test distinct fresh variables at each arity.
    This assertion concerns the finite test, not generation itself. -/
theorem freshExcludes {ds : List T} (c : ∀ d ∈ ds, d.Closed true)
    (g : ∀ d ∈ ds, ∀ n : Nat, ∀ {t},
      Red (((List.range n).map T.var).foldl T.app d) t → ¬ Silent.exposed t) :
    ¬ Carrier.Passes (table ds) :=
  Silent.excludes (w := B) ⟨c,fun d m => Silent.ofFresh (g d m),branches.2,reset⟩

end Presentation.Choice.Register
