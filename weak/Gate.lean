import InertTable

/-! A reduction with one competing pair of rules. -/
namespace Presentation.Choice.Four
open WeakCL T

def alternatives (m : T) := [m ⬝ K, m ⬝ (K ⬝ I)]
def gate (m : T) := table (alternatives m)

variable {m : T}

theorem negative (c : m.Closed true) (d : Shield.Dark m) (s : Bool) :
    ¬ Admits (gate m) s := by
  apply impossible
  intro t h
  simp only [alternatives,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact ⟨⟨c,trivial⟩,d.app _⟩
  · exact ⟨⟨c,trivial,rfl⟩,d.app _⟩

def delta := S ⬝ I ⬝ I
def loop := delta ⬝ delta

/-- One side of an arbitrary reduct of the loop. -/
inductive Side : T → Prop
  | base : Side delta
  | more {x} : Side x → Side (I ⬝ x)

private theorem delta_normal {x} (e : WeakCL.Step true delta x) : False := by
  cases e with
  | left h => cases h with
    | left h => cases h
    | right h => cases h
  | right h => cases h

private theorem Side.step {x y} (p : Side x) (e : WeakCL.Step true x y) : Side y := by
  induction p generalizing y with
  | base => exact (delta_normal e).elim
  | more p ih =>
    cases e with
    | i => exact p
    | left h => cases h
    | right h => exact .more (ih h)

private theorem turn {x y z} (l : Side x) (r : Side y) (e : WeakCL.Step true (x ⬝ y) z) :
    ∃ a b, z = a ⬝ b ∧ Side a ∧ Side b := by
  cases e with
  | left h => exact ⟨_,_,rfl,l.step h,r⟩
  | right h => exact ⟨_,_,rfl,l,r.step h⟩
  | s => cases l; exact ⟨_,_,rfl,.more r,.more r⟩
  | k => cases l
  | i => cases l

private theorem running {x y} (p : Red x y) (h : ∃ a b, x = a ⬝ b ∧ Side a ∧ Side b) :
    ¬ Shield.Idle y := by
  induction p with
  | refl =>
    obtain ⟨a,b,rfl,l,_⟩ := h
    intro idle
    cases l with
    | base => exact idle ⟨_,.s⟩
    | more => exact idle ⟨_,.left .i⟩
  | cons e _ ih =>
    obtain ⟨a,b,rfl,l,r⟩ := h
    exact ih (turn l r e)

theorem loop_dark : Shield.Dark loop := by
  rintro ⟨_,r,idle⟩
  exact running r ⟨_,_,rfl,.base,.base⟩ idle

theorem loop_closed : loop.Closed true := by
  have c : delta.Closed true := ⟨⟨trivial,rfl⟩,rfl⟩
  exact ⟨c,c⟩

abbrev Walk (m : T) := Inert.Path (alternatives m)

private theorem choose (h : Red m I) (a b : T) :
    Walk m (Z ⬝ a ⬝ b) a ∧ Walk m (Z ⬝ a ⬝ b) b := by
  have go (u : T) (mem : m ⬝ u ∈ alternatives m) : Walk m (Z ⬝ a ⬝ b) (u ⬝ a ⬝ b) := by
    have r : Red (m ⬝ u) u := (h.left u).trans (.single (.i rfl))
    exact .cons (.left (.left (.pick mem))) (Inert.ordinary ((r.left a).left b))
  exact ⟨(go K (by simp [alternatives])).trans (.single .k),
    (go (K ⬝ I) (by simp [alternatives])).trans (.cons (.left .k) (.single .i))⟩

def branch (u f : T) := S ⬝ (S ⬝ (K ⬝ Z) ⬝ (K ⬝ u)) ⬝ f

def fork := S ⬝ delta ⬝ delta

theorem fork_red (x : T) : Red (fork ⬝ x) (x ⬝ x ⬝ (x ⬝ x)) := by
  have h : Red (delta ⬝ x) (x ⬝ x) :=
    .cons .s (.cons (.left (.i rfl)) (.single (.right (.i rfl))))
  exact .cons .s (h.app h)

def menu (us : List T) : T := us.foldr branch fork

private theorem select (h : Red m I) (u f a : T) :
    Walk m (branch u f ⬝ a) u ∧ Walk m (branch u f ⬝ a) (f ⬝ a) := by
  have r : Walk m (branch u f ⬝ a) (Z ⬝ u ⬝ (f ⬝ a)) :=
    .cons .s (.cons (.left .s) (.cons (.left (.left .k)) (.single (.left (.right .k)))))
  exact ⟨r.trans (choose h _ _).1,r.trans (choose h _ _).2⟩

private theorem menu_spec (h : Red m I) (us : List T) (a : T) :
    Walk m (menu us ⬝ a) (a ⬝ a ⬝ (a ⬝ a)) ∧ ∀ t ∈ us, Walk m (menu us ⬝ a) t := by
  induction us with
  | nil => exact ⟨Inert.ordinary (fork_red a),by simp⟩
  | cons u us ih =>
    obtain ⟨p,q⟩ := select h u (menu us) a
    refine ⟨q.trans ih.1,fun t mem => ?_⟩
    rcases List.mem_cons.mp mem with e|e
    · cases e; exact p
    · exact q.trans (ih.2 _ e)

def atoms := [K,S,I,Z]
def seed := menu atoms ⬝ menu atoms

theorem reaches (h : Red m I) (t : Term 4) (c : t.Closed) :
    Path (gate m) (put seed) t := by
  rw [← put_view t c]
  apply putPath
  have spec := menu_spec h atoms (menu atoms)
  induction t with
  | param => cases c
  | sym j =>
    apply spec.2
    cases j using Fin.cases with
    | zero => exact List.Mem.head _
    | succ j =>
      cases j using Fin.cases with
      | zero => exact .tail _ (.head _)
      | succ j =>
        cases j using Fin.cases with
        | zero => exact .tail _ (.tail _ (.head _))
        | succ => exact .tail _ (.tail _ (.tail _ (.head _)))
  | app f a l r =>
    apply spec.1.trans
    change Walk m (seed ⬝ seed) (view f ⬝ view a)
    exact ((l c.1).map (· ⬝ seed) (fun e => Inert.Step.left e)).trans
      ((r c.2).map (view f ⬝ ·) (fun e => Inert.Step.right e))

theorem positive (h : Red m I) (s : Bool) : Admits (gate m) s :=
  ⟨put seed,.hole,Nat.zero_lt_one,fun _ => rfl,reaches h⟩

/-- Feed a final fixed argument to a function of one input. -/
def extra (f a : T) := S ⬝ f ⬝ (K ⬝ a)

theorem extra_red (f a x : T) : Red (extra f a ⬝ x) (f ⬝ x ⬝ a) :=
  .cons .s (.single (.right .k))

theorem extra_closed {f a : T} (p : f.Closed true) (q : a.Closed true) :
    (extra f a).Closed true := ⟨⟨trivial,p⟩,trivial,q⟩

def flipAnswer (d : T) := extra (extra d loop) I

theorem flipped (d x : T) : Red (flipAnswer d ⬝ x) (d ⬝ x ⬝ loop ⬝ I) :=
  (extra_red _ _ _).trans ((extra_red _ _ _).left _)

def instanceOf (code : T → T) (t : T) := gate (t ⬝ code t)

/-- The predicate can also specify a stricter form of generation.
    Only its two limits are used. No interpreter is assumed. -/
theorem diagonal (code : T → T) (closed : ∀ t, (code t).Closed true)
    (P : System 4 → Prop)
    (yes : ∀ m, Red m I → P (gate m))
    (no : ∀ m, m.Closed true → Shield.Dark m → ¬ P (gate m))
    (d : T) (cd : d.Closed true) :
    ¬ ∀ t, t.Closed true →
      (P (instanceOf code t) → Red (d ⬝ code t) K) ∧
      (¬ P (instanceOf code t) → Red (d ⬝ code t) (K ⬝ I)) := by
  intro decide
  let f := flipAnswer d
  have cf : f.Closed true := extra_closed (extra_closed cd loop_closed) rfl
  obtain ⟨pos,neg⟩ := decide f cf
  have back := flipped d (code f)
  have h : ¬ P (instanceOf code f) := by
    intro hp
    have r : Red (f ⬝ code f) loop :=
      back.trans ((((pos hp).left loop).left I).trans (.single .k))
    exact no (f ⬝ code f) ⟨cf,closed f⟩ (loop_dark.pre r) hp
  have r : Red (f ⬝ code f) I :=
    back.trans ((((neg h).left loop).left I).trans (.cons (.left .k) (.single (.i rfl))))
  exact h (yes _ r)

theorem noReader (code : T → T) (closed : ∀ t, (code t).Closed true)
    (d : T) (cd : d.Closed true) (s : Bool) :
    ¬ ∀ t, t.Closed true →
      (Admits (instanceOf code t) s → Red (d ⬝ code t) K) ∧
      (¬ Admits (instanceOf code t) s → Red (d ⬝ code t) (K ⬝ I)) :=
  diagonal code closed (fun R => Admits R s) (fun _ r => positive r s)
    (fun _ c h => negative c h s) d cd

end Presentation.Choice.Four
