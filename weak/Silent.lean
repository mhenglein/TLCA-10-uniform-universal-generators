import Carrier

/-! An ordinary alternative that never exposes a variable cannot help
    distinguish two open calls, even after commitment and duplication. -/
namespace Presentation.Choice.Silent
open WeakCL T Four Response Carrier

variable {x y z a b t u w : T} {ds : List T}

def exposed : T → Prop
  | .var _ => True
  | .app f _ => exposed f
  | _ => False

theorem exposed.step (h : exposed x) (e : WeakCL.Step true x y) : exposed y := by
  induction e with
  | k | s | i => cases h
  | left _ ih => exact ih h
  | right => exact h

theorem exposed.red (h : exposed x) (r : Red x y) : exposed y := by
  induction r with
  | refl => exact h
  | cons e _ ih => exact ih (h.step e)

theorem exposed.idle (h : exposed x) : Shield.Idle x := by
  induction x with
  | var => rintro ⟨_,e⟩; cases e
  | K | S | I => cases h
  | app f a ih _ =>
    rintro ⟨_,e⟩
    cases e with
    | left g => exact ih h ⟨_,g⟩
    | k | s | i => cases h

/-- Safety allows arbitrary ordinary arguments. The lemma ofFresh
    below reduces this universal quantifier to one list at each length. -/
def Safe (x : T) := ∀ (args : List T) {t}, Red (args.foldl T.app x) t → ¬ exposed t

theorem liftArgs (r : Red x y) (args : List T) :
    Red (args.foldl T.app x) (args.foldl T.app y) := by
  induction args generalizing x y with
  | nil => exact r
  | cons a _ ih => exact ih (r.left a)

theorem Safe.red (h : Safe x) (r : Red x y) : Safe y :=
  fun l _ p => h l ((liftArgs r l).trans p)

theorem Safe.pre (h : Safe y) (r : Red x y) : Safe x := by
  intro l t p f
  obtain ⟨_,g,d⟩ := (liftArgs r l).join p
  exact h l g (f.red d)

theorem Safe.app (h : Safe x) (a : T) : Safe (x ⬝ a) :=
  fun l => h (a :: l)

theorem ofDark (h : Shield.Dark x) : Safe x := by
  intro l
  induction l generalizing x with
  | nil => exact fun p f => h ⟨_,p,f.idle⟩
  | cons a _ ih => exact ih (h.app a)

/-- Cut at any variable-headed subtree of the ordinary skeleton.
    No consistency between different occurrences is required. -/
inductive Mask : T → T → Prop
  | k : Mask K K
  | s : Mask S S
  | i : Mask I I
  | app {x y a b : T} : Mask x y → Mask a b → Mask (x ⬝ a) (y ⬝ b)
  | cut {x y : T} : exposed x → Mask x y

theorem Mask.same (x : T) : Mask x x := by
  induction x with
  | K => exact .k
  | S => exact .s
  | I => exact .i
  | var => exact .cut trivial
  | app _ _ f g => exact .app f g

theorem Mask.step (e : Inert.Step ds x y) (m : Mask t x) :
    ∃ u, Red t u ∧ Mask u y := by
  induction e generalizing t with
  | pick =>
    cases m with
    | cut h => exact ⟨_,.refl,.cut h⟩
  | left _ ih =>
    cases m with
    | cut h => exact ⟨_,.refl,.cut h⟩
    | app l r =>
      obtain ⟨_,p,f⟩ := ih l
      exact ⟨_,p.left _,.app f r⟩
  | right _ ih =>
    cases m with
    | cut h => exact ⟨_,.refl,.cut h⟩
    | app l r =>
      obtain ⟨_,p,f⟩ := ih r
      exact ⟨_,p.right _,.app l f⟩
  | i =>
    cases m with
    | cut h => exact ⟨_,.refl,.cut h⟩
    | app l r =>
      cases l with
      | cut h => exact ⟨_,.refl,.cut h⟩
      | i => exact ⟨_,.single (.i rfl),r⟩
  | k =>
    cases m with
    | cut h => exact ⟨_,.refl,.cut h⟩
    | app l _ =>
      cases l with
      | cut h => exact ⟨_,.refl,.cut h⟩
      | app f v =>
        cases f with
        | cut h => exact ⟨_,.refl,.cut h⟩
        | k => exact ⟨_,.single .k,v⟩
  | s =>
    cases m with
    | cut h => exact ⟨_,.refl,.cut h⟩
    | app l c =>
      cases l with
      | cut h => exact ⟨_,.refl,.cut h⟩
      | app f b =>
        cases f with
        | cut h => exact ⟨_,.refl,.cut h⟩
        | app g a =>
          cases g with
          | cut h => exact ⟨_,.refl,.cut h⟩
          | s => exact ⟨_,.single .s,.app (.app a c) (.app b c)⟩

def Block (x : T) := ∃ t, Safe t ∧ Mask t x

theorem Block.app (h : Block x) (u : T) : Block (x ⬝ u) := by
  obtain ⟨t,d,m⟩ := h
  exact ⟨_,d.app Z,.app m (.cut trivial)⟩

theorem Block.step (h : Block x) (e : Inert.Step ds x y) : Block y := by
  obtain ⟨_,d,m⟩ := h
  obtain ⟨_,r,n⟩ := m.step e
  exact ⟨_,d.red r,n⟩

theorem Mask.head (m : Mask t x) (h : exposed x) : exposed t := by
  induction m with
  | k | s | i => cases h
  | cut p => exact p
  | app _ _ l _ => exact l h

theorem Block.ne (h : Block x) (g : exposed x) : False := by
  obtain ⟨_,d,m⟩ := h
  exact d [] .refl (m.head g)

theorem Mask.args (m : Mask t x) (l : List T) (ns : List Nat) (len : ns.length = l.length) :
    Mask ((ns.map T.var).foldl T.app t) (l.foldl T.app x) := by
  induction l generalizing t x ns with
  | nil =>
    cases ns with
    | nil => exact m
    | cons => cases len
  | cons a l ih =>
    cases ns with
    | nil => cases len
    | cons n ns =>
      exact ih (t := t ⬝ .var n) (x := x ⬝ a) (.app m (.cut trivial)) ns (Nat.succ.inj len)

theorem ofFresh (h : ∀ n : Nat, ∀ {t},
    Red (((List.range n).map T.var).foldl T.app x) t → ¬ exposed t) : Safe x := by
  intro l t r e
  have base := (Mask.same x).args l (List.range l.length) (List.length_range)
  suffices ∀ {a b z : T}, Inert.Path [] a b → Mask z a →
      ∃ v, Red z v ∧ Mask v b by
    obtain ⟨_,f,g⟩ := this (Inert.ordinary r) base
    exact h _ f (g.head e)
  intro a b z p
  induction p generalizing z with
  | refl => exact fun m => ⟨_,.refl,m⟩
  | cons d _ ih =>
    intro m
    obtain ⟨_,f,g⟩ := m.step d
    obtain ⟨_,u,n⟩ := ih g
    exact ⟨_,f.trans u,n⟩

/-- At an unchosen Z use the resetting image w. At a chosen Z
    it also suffices to remember that this region cannot respond. -/
inductive Image (w : T) : T → T → Prop
  | k : Image w K K
  | s : Image w S S
  | i : Image w I I
  | free (n : Nat) : Image w (.var (n+1)) (.var (n+1))
  | letter : Image w Z w
  | app {x y a b : T} : Image w x y → Image w a b → Image w (x ⬝ a) (y ⬝ b)
  | hide {x : T} : Block x → Image w x w

structure Model (ds : List T) (w : T) : Prop where
  pure : ∀ d ∈ ds, d.Closed true
  safe : ∀ d ∈ ds, Safe d
  closed : w.Closed true
  reset : ∀ a, Red (w ⬝ a) w

theorem advance (h : Model ds w) (e : Inert.Step ds x y) (p : Image w x z) :
    ∃ t, Red z t ∧ Image w y t := by
  induction e generalizing z with
  | pick m =>
    cases p with
    | letter => exact ⟨_,.refl,.hide ⟨_,h.safe _ m,.same _⟩⟩
    | hide d => exact ⟨_,.refl,.hide (d.step (.pick m))⟩
  | left e ih =>
    cases p with
    | hide d => exact ⟨_,.refl,.hide (d.step (.left e))⟩
    | app l r =>
      obtain ⟨_,g,f⟩ := ih l
      exact ⟨_,g.left _,.app f r⟩
  | right e ih =>
    cases p with
    | hide d => exact ⟨_,.refl,.hide (d.step (.right e))⟩
    | app l r =>
      obtain ⟨_,g,f⟩ := ih r
      exact ⟨_,g.right _,.app l f⟩
  | @i a =>
    cases p with
    | hide d => exact ⟨_,.refl,.hide (d.step (ds := ds) .i)⟩
    | app f r =>
      cases f with
      | hide d => exact ⟨_,h.reset _,.hide ((d.app a).step (ds := ds) .i)⟩
      | i => exact ⟨_,.single (.i rfl),r⟩
  | @k a b =>
    cases p with
    | hide d => exact ⟨_,.refl,.hide (d.step (ds := ds) .k)⟩
    | app f _ =>
      cases f with
      | hide d => exact ⟨_,h.reset _,.hide ((d.app b).step (ds := ds) .k)⟩
      | app l m =>
        cases l with
        | hide d =>
          exact ⟨_,((h.reset _).left _).trans (h.reset _),.hide (((d.app a).app b).step (ds := ds) .k)⟩
        | k => exact ⟨_,.single .k,m⟩
  | @s a b c =>
    cases p with
    | hide d => exact ⟨_,.refl,.hide (d.step (ds := ds) .s)⟩
    | app f r =>
      cases f with
      | hide d => exact ⟨_,h.reset _,.hide ((d.app c).step (ds := ds) .s)⟩
      | app l m =>
        cases l with
        | hide d =>
          exact ⟨_,((h.reset _).left _).trans (h.reset _),.hide (((d.app b).app c).step (ds := ds) .s)⟩
        | app g n =>
          cases g with
          | hide d =>
            have rr (x y z : T) : Red (w ⬝ x ⬝ y ⬝ z) w :=
              (((h.reset x).left y).left z).trans (((h.reset y).left z).trans (h.reset z))
            exact ⟨_,rr _ _ _,.hide ((((d.app a).app b).app c).step (ds := ds) .s)⟩
          | s => exact ⟨_,.single .s,.app (.app n r) (.app m r)⟩

theorem project (h : Model ds w) (r : Inert.Path ds x y) (p : Image w x z) :
    ∃ t, Red z t ∧ Image w y t := by
  induction r generalizing z with
  | refl => exact ⟨_,.refl,p⟩
  | cons e _ ih =>
    obtain ⟨_,a,d⟩ := advance h e p
    obtain ⟨_,b,f⟩ := ih d
    exact ⟨_,a.trans b,f⟩

/-- Variables 1 and 2 in view are the test variable and the fresh
    argument. In a protected term, every 1 is inside a call whose
    argument omits 2. We may have bare occurrences of 2 elsewhere. -/
def fresh : T → Prop
  | .var j => j ≠ 2
  | .app a b => fresh a ∧ fresh b
  | _ => True

theorem fresh.closed (c : x.Closed true) : fresh x := by
  induction x with
  | app _ _ l r => exact ⟨l c.1,r c.2⟩
  | var => cases c
  | _ => trivial

theorem fresh.step (p : fresh x) (e : WeakCL.Step true x y) : fresh y := by
  induction e with
  | k => exact p.1.2
  | s => exact ⟨⟨p.1.1.2,p.2⟩,p.1.2,p.2⟩
  | i => exact p.2
  | left _ f => exact ⟨f p.1,p.2⟩
  | right _ f => exact ⟨p.1,f p.2⟩

theorem fresh.red (p : fresh x) (r : Red x y) : fresh y := by
  induction r with
  | refl => exact p
  | cons e _ ih => exact ih (p.step e)

inductive Protected : T → Prop
  | k : Protected K
  | s : Protected S
  | i : Protected I
  | other (n : Nat) : n ≠ 1 → Protected (.var n)
  | app {a b : T} : Protected a → Protected b → Protected (a ⬝ b)
  | call {a : T} : fresh a → Protected (.var 1 ⬝ a)

theorem Protected.closed (c : x.Closed true) : Protected x := by
  induction x with
  | K => exact .k
  | S => exact .s
  | I => exact .i
  | app _ _ l r => exact .app (l c.1) (r c.2)
  | var => cases c

theorem Protected.step (h : Protected x) (e : WeakCL.Step true x y) : Protected y := by
  induction e with
  | k =>
    cases h with
    | app f _ => cases f with | app _ a => exact a
  | s =>
    cases h with
    | app f c =>
      cases f with
      | app g b => cases g with | app _ a => exact .app (.app a c) (.app b c)
  | i => cases h with | app _ a => exact a
  | left e ih =>
    cases h with
    | call => cases e
    | app l r => exact .app (ih l) r
  | right e ih =>
    cases h with
    | call a => exact .call (a.step e)
    | app l r => exact .app l (ih r)

theorem Protected.red (h : Protected x) (r : Red x y) : Protected y := by
  induction r with
  | refl => exact h
  | cons e _ ih => exact ih (h.step e)

theorem atom {n} (d : Image w (.var (n+1)) t) : t = .var (n+1) := by
  cases d with
  | hide h => exact (h.ne trivial).elim
  | free => rfl

theorem reflect (d : Image w (.var 1 ⬝ .var 2) t) : t = .var 1 ⬝ .var 2 := by
  cases d with
  | hide h => exact (h.ne trivial).elim
  | app f g => rw [atom f, atom g]

theorem covered {r v : U} (h : Covered r v) (c : w.Closed true)
    (d : Image w (view r) t) (f : fresh t) : Protected t := by
  induction h generalizing t with
  | atom j =>
    cases j using Fin.cases with
    | zero =>
      change Image w K t at d
      cases d with
      | k => exact .k
      | hide => exact .closed c
    | succ j =>
      cases j using Fin.cases with
      | zero =>
        change Image w S t at d
        cases d with
        | s => exact .s
        | hide => exact .closed c
      | succ j =>
        cases j using Fin.cases with
        | zero =>
          change Image w I t at d
          cases d with
          | i => exact .i
          | hide => exact .closed c
        | succ j =>
          have eq : j = 0 := Subsingleton.elim ..
          cases eq
          change Image w Z t at d
          cases d with
          | letter | hide => exact .closed c
  | app _ _ l r =>
    rw [view] at d
    cases d with
    | hide => exact .closed c
    | app a b => exact .app (l a f.1) (r b f.2)
  | use u =>
    change Image w (.var 1 ⬝ view u) t at d
    cases d with
    | hide => exact .closed c
    | app a _ => rw [atom a]; exact .call f.2

theorem init (b : T) (c : w.Closed true) :
    ∃ t, Image w (view (put b)) t ∧ fresh t := by
  induction b with
  | var => exact ⟨_,.letter,.closed c⟩
  | K => exact ⟨_,.k,trivial⟩
  | S => exact ⟨_,.s,trivial⟩
  | I => exact ⟨_,.i,trivial⟩
  | app _ _ f g =>
    obtain ⟨_,l,a⟩ := f
    obtain ⟨_,r,b⟩ := g
    exact ⟨_,.app l r,a,b⟩

theorem normal (r : Red (.var 1 ⬝ .var 2) x) : x = .var 1 ⬝ .var 2 := by
  cases r with
  | refl => rfl
  | cons e _ =>
    cases e with
    | left d | right d => cases d

theorem unprotected : ¬ Protected (.var 1 ⬝ .var 2) := by
  intro p
  cases p with
  | call h => exact h rfl
  | app a _ => cases a with | other _ h => exact h rfl

/-- No witness, including an arbitrary closed caller using the switch. -/
theorem excludes (h : Model ds w) : ¬ Passes (table ds) := by
  rintro ⟨b,e,l,r,p,d⟩
  obtain ⟨t,img,f⟩ := init b h.closed
  have j : Image w (view (put b ◇ Response.p 0)) (t ⬝ .var 1) := .app img (.free 0)
  obtain ⟨_,a,im⟩ := project h (viewPath h.pure l) (.app j (.free 1))
  rw [reflect im] at a
  obtain ⟨_,g,n⟩ := project h (viewPath h.pure p) j
  have s : fresh (t ⬝ .var 1) := ⟨f,by intro e; cases e⟩
  have p := (covered d h.closed n (s.red g)).app (.other 2 (by decide))
  obtain ⟨_,u,v⟩ := a.join (g.left (.var 2))
  rw [normal u] at v
  exact unprotected (p.red v)

end Presentation.Choice.Silent
