import CarrierStream
import Delay
import Sharp

/-! A branch need only supply an argument to every surviving occurrence
    of a distinguished variable. Its other path preserves one fresh call. -/
namespace Presentation.Choice.Carrier
open WeakCL T Four Machine Splice Response

variable {R : System 4} {b q y t u m : T} {r e : U}

/-- Read an endpoint on variable 0 and its fixed remnant together.
    In the last clause the argument can contain further occurrences. -/
inductive Covered : U → U → Prop
  | atom (j) : Covered (.sym j) (.sym j)
  | app {x y a d} : Covered x a → Covered y d → Covered (x ◇ y) (a ◇ d)
  | use (w) : Covered (p 0 ◇ w) k

/-- 0 is the variable being carried. The extra argument 1 occurs only
    in the first path. As everywhere in Four, put converts T variables to Z. -/
def Test (R : System 4) (b : T) (e : U) :=
  Path R (put b ◇ p 0 ◇ p 1) (p 0 ◇ p 1) ∧
  ∃ r, Path R (put b ◇ p 0) r ∧ Covered r e

def Passes (R : System 4) := ∃ b e, Test R b e

theorem Covered.closed (h : Covered r e) : e.Closed := by
  induction h with
  | atom | use => trivial
  | app _ _ l g => exact ⟨l,g⟩

theorem selfCovered (a : T) : Covered (put a) (put a) := by
  induction a with
  | app _ _ f g => exact .app f g
  | _ => exact .atom _

theorem weaker (h : Cert R) : Passes R := by
  obtain ⟨b,a,l,g⟩ := h
  exact ⟨b,put a,pair l .refl,_,g,selfCovered a⟩

def Carries (R : System 4) (y q : T) :=
  ∀ f : T, Path R (put (y ⬝ f)) (put (K ⬝ K ⬝ (f ⬝ q)))

theorem Covered.collapse (h : Covered r e) (o : Ordinary R) (c : Carries R y q) :
    Path R (subst (fun _ => put y) r) e := by
  induction h with
  | atom => exact .refl
  | app _ _ l g => exact pair l g
  | use w =>
    let f : U := subst (fun _ => put y) w
    have d : f.Closed := by
      unfold f
      induction w with
      | sym => trivial
      | param => exact put_closed _
      | app _ _ l g => exact ⟨l,g⟩
    have l := c (view f)
    rw [put,put_view f d] at l
    have drop : Red (K ⬝ K ⬝ (view f ⬝ q)) K := .single .k
    exact l.trans (o drop)

theorem Test.resume (h : Test R b e) (c : Carries R y q) :
    Carries R (b ⬝ y) q := by
  intro f
  have l := specialize h.1 (fun n => if n = 0 then put y else put f)
  simp only [subst,subst_put] at l
  exact l.trans (c f)

theorem Test.stop (h : Test R b e) (o : Ordinary R) (c : Carries R y q) :
    Path R (put (b ⬝ y)) e := by
  obtain ⟨r,l,a⟩ := h.2
  have j := specialize l (fun _ => put y)
  simp only [subst,subst_put] at j
  exact j.trans (a.collapse o c)

/-- Cell selectors for the stream, applied only when a caller requests them. -/
def reader : E 1 := v 0 ◆ .lit K
def next : E 1 := v 0 ◆ (.lit K ◆ .lit I)
def seed : E 1 := .lit K ◆ .lit K ◆ (v 0 ◆ .lit (stream 0))
def shift : E 2 := v 1 ◆ (.lit S ◆ (.lit K ◆ v 0) ◆ .lit (lam next))

theorem readCell (t u : T) : Red (lam reader ⬝ (lam cell ⬝ t ⬝ u)) t :=
  (fire reader (fun _ => lam cell ⬝ t ⬝ u)).trans
    ((fire cell (x3 t u K)).trans (.single .k))

theorem nextCell (t u : T) : Red (lam next ⬝ (lam cell ⬝ t ⬝ u)) u :=
  (fire next (fun _ => lam cell ⬝ t ⬝ u)).trans
    ((fire cell (x3 t u (K ⬝ I))).trans (.cons (.left .k) (.single (.i rfl))))

theorem initial (o : Ordinary R) : Carries R (lam seed) (stream 0) :=
  fun f => o (fire seed (fun _ => f))

theorem Carries.red (c : Carries R y q) (o : Ordinary R) (r : Red q u) :
    Carries R y u :=
  fun f => (c f).trans (o ((r.right f).right _))

theorem Carries.shift (c : Carries R y q) (o : Ordinary R) :
    Carries R (lam Carrier.shift ⬝ y) (lam next ⬝ q) := by
  intro f
  have r : Red (S ⬝ (K ⬝ f) ⬝ lam next ⬝ q) (f ⬝ (lam next ⬝ q)) :=
    .cons .s (.single (.left .k))
  exact (o (fire Carrier.shift (x2 y f))).trans
    ((c (S ⬝ (K ⬝ f) ⬝ lam next)).trans (o (r.right _)))


/-- Keep the current display inside a K redex until deciding to continue.
    Only the final argument, not the display itself, contains the test. -/
def drive (b : T) : E 2 :=
  .lit K ◆ (v 1 ◆ v 1) ◆ (v 0 ◆ .lit (lam reader)) ◆
    (.lit b ◆ (.lit (lam shift) ◆ v 0))

def run (b : T) := lam (drive b) ⬝ lam (drive b)
def source (b : T) := run b ⬝ lam seed

theorem unfoldRun (b y : T) : Red (run b ⬝ y)
    (K ⬝ run b ⬝ (y ⬝ lam reader) ⬝ (b ⬝ (lam shift ⬝ y))) :=
  fire (drive b) (x2 (lam (drive b)) y)

def At (R : System 4) (b q : T) :=
  ∃ y, Path R (put (source b)) (put (run b ⬝ y)) ∧ Carries R y q

theorem follow (o : Ordinary R) (h : Test R b e) (w : Walk q u) :
    At R b q → At R b u := by
  induction w with
  | ski r =>
    rintro ⟨y,l,c⟩
    exact ⟨_,l,c.red o r⟩
  | skip t x =>
    rintro ⟨y,l,c⟩
    have f : Red (run b ⬝ y) (run b ⬝ (b ⬝ (lam shift ⬝ y))) :=
      (unfoldRun b y).trans (.single (.left .k))
    exact ⟨_,l.trans (o f),h.resume ((c.shift o).red o (nextCell t x))⟩
  | trans _ _ f g => exact fun r => g (f r)

/-- End at the unreduced K redex. The literal argument a can itself be
    a redex. The same closed source and the same e work for every a. -/
theorem output (o : Ordinary R) (h : Test R b e) (a : U) (d : a.Closed) :
    Path R (put (source b)) (k ◇ put (run b) ◇ (k ◇ k ◇ a) ◇ e) := by
  obtain ⟨u,w⟩ := cover a d
  obtain ⟨y,l,c⟩ := follow o h w ⟨_,.refl,initial o⟩
  have display := (c (lam reader)).trans (o ((readCell (view a) u).right (K ⬝ K)))
  simp only [put,put_view a d] at display
  exact l.trans ((o (unfoldRun b y)).trans
    (pair (pair .refl display) (h.stop o (c.shift o))))

theorem generates (o : Ordinary R) (h : Passes R) (one : Bool) :
    Admits R one := by
  obtain ⟨b,e,d⟩ := h
  exact ⟨put (source b),
    .app (.app (.fixed (k ◇ put (run b))) (.app (.fixed (k ◇ k)) .hole)) (.fixed e),
    Nat.zero_lt_one, fun _ => rfl, output o d⟩

/-- Closed boxes cannot hide the variable, its application or its argument
    when that argument is itself the second free variable. -/
theorem Covered.project {u : U} (c : Covered r e) (d : Delay.Rel m r u) :
    ∃ f, Covered u f := by
  induction c generalizing u with
  | atom =>
    cases d with
    | sym | box => exact ⟨_,.atom _⟩
  | app _ _ l g =>
    cases d with
    | box => exact ⟨_,.atom _⟩
    | app a b =>
      obtain ⟨_,x⟩ := l a
      obtain ⟨_,y⟩ := g b
      exact ⟨_,.app x y⟩
  | use =>
    cases d with
    | box _ _ h => cases h.1
    | app a _ =>
      cases a with
      | param => exact ⟨_,.use _⟩
      | box _ _ h => cases h

theorem unchanged {w : U} (d : Delay.Rel m (p 0 ◇ p 1) w) :
    w = p 0 ◇ p 1 := by
  cases d with
  | box _ _ h => cases h.1
  | app a b =>
    cases a with
    | box _ _ h => cases h
    | param =>
      cases b with
      | box _ _ h => cases h
      | param => rfl

theorem delay (d : m.Closed true) (b : T) :
    (∃ e, Test (gate m) b e) ↔ ∃ e, Test (Unary.system m) b e := by
  constructor
  · rintro ⟨e,l,r,q,c⟩
    obtain ⟨_,g,rel⟩ := Delay.project d l (Delay.same _ _)
    obtain ⟨_,h,mv⟩ := Delay.project d q (Delay.same _ _)
    obtain ⟨f,a⟩ := c.project mv
    rw [unchanged rel] at g
    exact ⟨f,g,_,h,a⟩
  · rintro ⟨e,l,r,q,c⟩
    exact ⟨e,Delay.forget l,r,Delay.forget q,c⟩

theorem arities (d : m.Closed true) :
    Passes (gate m) ↔ Passes (Unary.system m) :=
  exists_congr (delay d)

/-- The gate of the strict example passes the test without a bare generator.
    The two dark gates fail even this relaxed test. -/
theorem controls :
    (Passes (gate Strict.switch) ∧ ¬ Bare (gate Strict.switch)) ∧
    (Passes (Unary.system Strict.switch) ∧ ¬ Bare (Unary.system Strict.switch)) ∧
    (¬ Passes (gate loop) ∧ ¬ Passes (Unary.system loop)) :=
  ⟨⟨weaker ⟨_,_,Strict.gateExit⟩,Strict.gateStrict.2⟩,
    ⟨weaker ⟨_,_,Strict.unaryExit⟩,Strict.unaryStrict.2⟩,
    ⟨fun h => Machine.noInstance true (generates (ordinaryGate _) h true),
     fun h => Unary.excluded loop_closed loop_dark true (generates (ordinaryUnary _) h true)⟩⟩

/-- A compact positive input. Its right branch sends x to Ω (x Ω).
    This exercises the use clause at a variable which is still present. -/
def blocked := S ⬝ (K ⬝ loop) ⬝ (S ⬝ I ⬝ (K ⬝ loop))
def sample := extra (extra I I) blocked

theorem sampleClosed : sample.Closed true :=
  extra_closed (extra_closed rfl rfl)
    ⟨⟨trivial,trivial,loop_closed⟩,⟨trivial,rfl⟩,trivial,loop_closed⟩

theorem chooseSample (x : T) : Red (sample ⬝ x) (x ⬝ I ⬝ blocked) :=
  (extra_red _ _ _).trans (((extra_red _ _ _).left _).trans
    (((show Red (I ⬝ x) x from .single (.i rfl)).left _).left _))

private theorem select {x a : T} (d : x ∈ alternatives sample)
    (l : Red x a) (h : a.Closed true) :
    Path (Unary.system sample) (put Z ◇ p 0) (put a ◇ p 0) := by
  apply Delay.openBox d
  · rwa [view_put h]
  · unfold Delay.Pure
    rwa [view_put h]

theorem sampleTest : Test (Unary.system sample) Z (put loop ◇ k) := by
  let B := unaryBasis sample
  have l : Red (sample ⬝ K) I := (chooseSample K).trans (.single .k)
  have g : Red (sample ⬝ (K ⬝ I)) blocked :=
    (chooseSample _).trans (.cons (.left .k) (.single (.i rfl)))
  refine ⟨pair ((select (.head _) l rfl).trans (B.I _)) .refl,
    put loop ◇ (p 0 ◇ put loop),?_,.app ?_ (.use _)⟩
  · have hit := select (.tail _ (.head _)) g sampleClosed.2.2
    exact hit.trans ((B.S _ _ _).trans (pair (B.K _ _)
      ((B.S _ _ _).trans (pair (B.I _) (B.K _ _)))))
  · exact selfCovered loop

theorem sampleWorks (one : Bool) :
    Admits (gate sample) one ∧ Admits (Unary.system sample) one := by
  have h : Passes (Unary.system sample) := ⟨_,_,sampleTest⟩
  exact ⟨generates (ordinaryGate _) ((arities sampleClosed).mpr h) one,
    generates (ordinaryUnary _) h one⟩

theorem machine {n} (prog : Program n) (j : Fin n) (l r : Word) :
    (Passes (gate (parameter prog j l r)) ↔ Halts prog j l r) ∧
    (Passes (Unary.system (parameter prog j l r)) ↔ Halts prog j l r) := by
  have h : Passes (gate (parameter prog j l r)) ↔ Halts prog j l r :=
    ⟨fun g => (gate_iff ..).mp (generates (ordinaryGate _) g true),
     fun g => weaker (bareExit (gateBasis _) ((gateBare_iff ..).mpr g))⟩
  exact ⟨h,(arities (parameter_closed ..)).symm.trans h⟩

end Presentation.Choice.Carrier
