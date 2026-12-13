import Register
import HeadBound

/-! Ordinary observation of F v. Here variable 0 is genuinely free until
    specialization. In the four-letter source, put instead maps variables to Z. -/
namespace Presentation.Choice.Filtered
open WeakCL T Four Machine Splice
open Register (switch B reset)
open Carrier (Walk cell stream reader next readCell nextCell)

variable {f j t u q y : T} {n : Nat} {R : System 4}

/-- The closed SKI function j represents the surrounding expression.
    The response can have any finite list of extra arguments. -/
def Probe (f j : T) (n : Nat) :=
  ∃ args : List T, args.length = n ∧ Red (j ⬝ (f ⬝ .var 0)) (args.foldl T.app (.var 0))

def Readable (f : T) := ∃ j : T, j.Closed true ∧ ∃ n, Probe f j n

/-- Abstraction transfers an arbitrary pure expression, with repeated slots. -/
theorem ofExpression (e : E 1) (c : pureE e) (args : List T)
    (p : Red (eval (Sum.elim (fun _ => f ⬝ .var 0) Empty.elim) e)
      (args.foldl T.app (.var 0))) : Readable f :=
  ⟨lam e,lam_closed e c,args.length,args,rfl,(fire e (fun _ => f ⬝ .var 0)).trans p⟩

def fill (q : T) : T → T
  | .var _ => q
  | a ⬝ b => fill q a ⬝ fill q b
  | K => K
  | S => S
  | I => I

theorem fillClosed (q : T) (c : t.Closed true) : fill q t = t := by
  induction t with
  | var => cases c
  | app _ _ l r => simp only [fill,l c.1,r c.2]
  | _ => rfl

theorem fillRed (q : T) (p : Red t u) : Red (fill q t) (fill q u) := by
  refine p.map (fill q) ?_
  intro a b d
  induction d with
  | k => exact .k
  | s => exact .s
  | i => exact .i rfl
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

def wrap : Nat → T → T
  | 0, q => q
  | n+1, q => K ⬝ wrap n q

theorem wrapRed (n : Nat) (p : Red t u) : Red (wrap n t) (wrap n u) := by
  induction n with
  | zero => exact p
  | succ _ ih => exact ih.right K

theorem strip (args : List T) (q : T) :
    Red (args.foldl T.app (wrap args.length q)) q := by
  induction args with
  | nil => exact .refl
  | cons a xs ih =>
    exact (Silent.liftArgs (show Red (K ⬝ wrap xs.length q ⬝ a) _ from .single .k) xs).trans ih

theorem decode (c : f.Closed true) (d : j.Closed true) (p : Probe f j n) (q : T) :
    Red (j ⬝ (f ⬝ wrap n q)) q := by
  obtain ⟨args,rfl,h⟩ := p
  have go (w : T) (xs : List T) (a : T) :
      fill w (xs.foldl T.app a) = (xs.map (fill w)).foldl T.app (fill w a) := by
    induction xs generalizing a with
    | nil => rfl
    | cons x xs ih => exact ih (a ⬝ x)
  have path := fillRed (wrap args.length q) h
  rw [go] at path
  simp only [fill,fillClosed _ c,fillClosed _ d] at path
  exact path.trans (by simpa only [List.length_map] using strip (args.map (fill (wrap args.length q))) q)

def store : E 4 := v 3 ◆ v 3 ◆ v 2 ◆ (v 0 ◆ (v 2 ◆ v 1))
def D (f : T) := lam store ⬝ lam store ⬝ f
def A (f : T) := D f ⬝ I

theorem update (f s x : T) : Red (D f ⬝ s ⬝ x) (D f ⬝ (x ⬝ (f ⬝ s))) :=
  fire store (x4 (lam store) f s x)

theorem closed (c : f.Closed true) : (A f).Closed true := by
  have a := lam_closed store ⟨⟨⟨trivial,trivial⟩,trivial⟩,trivial,trivial,trivial⟩
  exact ⟨⟨⟨a,a⟩,c⟩,rfl⟩

theorem headVar {i : Nat} (r : Red t (.var i)) : Heads t (.var i) := by
  obtain ⟨_,p,a⟩ := HeadBound.project r
  cases a
  exact p

/-- The delayed update of equation (7), without reference to numerical step counts.
    Head projection preserves the three literal argument slots separately. -/
theorem delayed (i k l m : Nat) :
    ∃ a b z, Heads (lam store ⬝ .var i ⬝ .var k ⬝ .var l ⬝ .var m)
        (.var i ⬝ a ⬝ b ⬝ z) ∧
      Heads a (.var i) ∧ Heads b (.var k) ∧ Red z (.var m ⬝ (.var k ⬝ .var l)) := by
  have eq : Red (lam store ⬝ .var i ⬝ .var k ⬝ .var l ⬝ .var m)
      (.var i ⬝ .var i ⬝ .var k ⬝ (.var m ⬝ (.var k ⬝ .var l))) :=
    fire store (x4 (.var i) (.var k) (.var l) (.var m))
  obtain ⟨_,path,rel⟩ := HeadBound.project eq
  cases rel with | app u rz =>
    cases u with | app w rb =>
      cases w with | app h ra =>
        cases h
        exact ⟨_,_,_,path,headVar ra,headVar rb,rz⟩

theorem probeSelf : Probe (S ⬝ I ⬝ I) I 1 := by
  refine ⟨[.var 0],rfl,?_⟩
  exact .cons (.i rfl) (.cons .s (.cons (.left (.i rfl)) (.single (.right (.i rfl)))))

theorem readableSelf : Readable (S ⬝ I ⬝ I) :=
  ⟨I,rfl,1,probeSelf⟩

theorem unreadableErase : ¬ Readable (K ⬝ I) := by
  rintro ⟨j,c,_,args,_,p⟩
  obtain ⟨z,r,h⟩ := p.join (show Red _ (j ⬝ I) from .single (.right .k))
  have keep : ∀ {x y}, Inert.Path [] x y → x.Closed true → y.Closed true := by
    intro x y path
    induction path with
    | refl => exact id
    | cons e _ ih => exact fun a => ih (Inert.pureStep e a).2
  have g : z.Closed true := keep (Inert.ordinary h) ⟨c,rfl⟩
  have block {x : T} (a : Silent.exposed x) : ¬ x.Closed true := by
    induction x with
    | app _ _ l _ => exact fun k => l a k.1
    | var => exact fun k => by cases k
    | _ => cases a
  have carry (xs : List T) (x : T) (a : Silent.exposed x) :
      Silent.exposed (xs.foldl T.app x) := by
    induction xs generalizing x with
    | nil => exact a
    | cons t _ ih => exact ih (x ⬝ t) a
  exact block ((carry args (.var 0) trivial).red r) g

def init (n : Nat) := K ⬝ wrap n (stream 0)

def layers : Nat → E 1 → E 1
  | 0, x => x
  | n+1, x => .lit K ◆ layers n x

theorem layersEval (n : Nat) (x : E 1) (a : Fin 1 ⊕ Empty → T) :
    eval a (layers n x) = wrap n (eval a x) := by
  induction n with
  | zero => rfl
  | succ _ ih => simp only [layers,wrap,eval,ih]

def advance (j : T) (n : Nat) := lam (layers n (.lit (lam next) ◆ (.lit j ◆ v 0)))
def read (j : T) := lam (.lit (lam reader) ◆ (.lit j ◆ v (m := 1) 0))

theorem advanceEq (c : f.Closed true) (d : j.Closed true) (p : Probe f j n) (q : T) :
    Red (advance j n ⬝ (f ⬝ wrap n q)) (wrap n (lam next ⬝ q)) := by
  have path := fire (layers n (.lit (lam next) ◆ (.lit j ◆ v 0))) (fun _ => f ⬝ wrap n q)
  rw [layersEval] at path
  exact path.trans (wrapRed n ((decode c d p q).right _))

theorem readEq (c : f.Closed true) (d : j.Closed true) (p : Probe f j n) (q : T) :
    Red (read j ⬝ (f ⬝ wrap n q)) (lam reader ⬝ q) :=
  (fire (.lit (lam reader) ◆ (.lit j ◆ v (m := 1) 0)) (fun _ => f ⬝ wrap n q)).trans
    ((decode c d p q).right _)

def driver (j : T) (n : Nat) : E 2 :=
  .lit K ◆ (v 1 ◆ v 1 ◆ (v 0 ◆ .lit (advance j n))) ◆ (v 0 ◆ .lit (read j))
def run (j : T) (n : Nat) := lam (driver j n) ⬝ lam (driver j n)
def source (j : T) (n : Nat) := run j n ⬝ (Z ⬝ init n)

theorem unfoldRun (j : T) (n : Nat) (y : T) :
    Red (run j n ⬝ y) (K ⬝ (run j n ⬝ (y ⬝ advance j n)) ⬝ (y ⬝ read j)) :=
  fire (driver j n) (x2 (lam (driver j n)) y)

def Ready (R : System 4) (f : T) (n : Nat) (y q : T) :=
  Path R (put y) (put B) ∧ Path R (put y) (put (D f ⬝ wrap n q))

theorem initial (c : f.Closed true) (n : Nat) :
    Ready (Unary.system (switch (A f))) f n (Z ⬝ init n) (stream 0) := by
  have choose {x a : T} (m : x ∈ alternatives (switch (A f))) (p : Red x a)
      (d : a.Closed true) :
      Path (Unary.system (switch (A f))) (put (Z ⬝ init n)) (put (a ⬝ init n)) := by
    apply Delay.openBox (t := put a) m
    · rwa [view_put d]
    · unfold Delay.Pure
      rwa [view_put d]
  have o : Ordinary (Unary.system (switch (A f))) := ordinaryUnary _
  exact ⟨(choose (.tail _ (.head _)) (Register.right _) Register.branches.2).trans (o (reset _)),
    (choose (.head _) (Register.left _) (closed c)).trans
      (o ((update f I (init n)).trans (.single (.right .k))))⟩

def At (R : System 4) (f j : T) (n : Nat) (q : T) :=
  ∃ y, Path R (put (source j n)) (put (run j n ⬝ y)) ∧ Ready R f n y q

theorem follow (c : f.Closed true) (d : j.Closed true) (p : Probe f j n)
    (o : Ordinary R) (w : Walk q u) : At R f j n q → At R f j n u := by
  induction w with
  | ski r =>
    rintro ⟨y,path,b,l⟩
    exact ⟨y,path,b,l.trans (o ((wrapRed n r).right _))⟩
  | skip t q =>
    rintro ⟨y,path,b,l⟩
    have skip := (unfoldRun j n y).trans (.single .k)
    have eq := (advanceEq c d p _).trans (wrapRed n (nextCell t q))
    have adv := (update f _ (advance j n)).trans (Steps.right eq (D f))
    exact ⟨y ⬝ advance j n,path.trans (o skip),
      (pair b .refl).trans (o (reset _)), (pair l .refl).trans (o adv)⟩
  | trans _ _ a b => exact fun h => b (a h)

theorem output (c : f.Closed true) (d : j.Closed true) (p : Probe f j n)
    (t : Term 4) (a : t.Closed) :
    Path (Unary.system (switch (A f))) (put (source j n))
      (put (K ⬝ (run j n ⬝ B)) ◇ (put (D f) ◇ t)) := by
  have o : Ordinary (Unary.system (switch (A f))) := ordinaryUnary _
  obtain ⟨u,w⟩ := Carrier.cover t a
  obtain ⟨y,path,b,l⟩ := follow c d p o w ⟨_,.refl,initial c n⟩
  have eq := (readEq c d p _).trans (readCell (view t) u)
  have showEntry := (pair l .refl).trans (o ((update f _ (read j)).trans (Steps.right eq (D f))))
  rw [put,put_view t a] at showEntry
  exact path.trans ((o (unfoldRun j n y)).trans
    (pair (pair .refl (pair .refl ((pair b .refl).trans (o (reset _))))) showEntry))

theorem generates (c : f.Closed true) (h : Readable f) (one : Bool) :
    Admits (gate (switch (A f))) one ∧ Admits (Unary.system (switch (A f))) one := by
  obtain ⟨j,d,n,p⟩ := h
  have g : Admits (Unary.system (switch (A f))) one :=
    ⟨put (source j n),.app (.fixed (put (K ⬝ (run j n ⬝ B)))) (.app (.fixed (put (D f))) .hole),
      Nat.zero_lt_one,fun _ => rfl,output c d p⟩
  exact ⟨Unary.included g,g⟩

/-- Concrete repeated use of the variable and the bare fourth letter. -/
theorem bare :
    Path (Unary.system (switch (A (S ⬝ I ⬝ I)))) (put (source I 1))
      (put (K ⬝ (run I 1 ⬝ B)) ◇ (put (D (S ⬝ I ⬝ I)) ◇ put Z)) := by
  exact output (j := I) (n := 1) (f := S ⬝ I ⬝ I) ⟨⟨trivial,rfl⟩,rfl⟩ rfl probeSelf _ (put_closed Z)

end Presentation.Choice.Filtered
