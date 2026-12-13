import SavedImage

/-! The first slot records the competing ordinary application.
    The second slot can be programmed independently. -/
namespace Presentation.Choice.Saved
open WeakCL T Four Machine Splice Silent

variable {a b s t u w e : T}

theorem Observed.pre (h : Observed t) (p : Red s t) : Observed s := by
  obtain ⟨_,d,r⟩ := h
  exact ⟨_,p.trans d,r⟩

theorem Observed.red (h : Observed s) (p : Red s t) : Observed t := by
  obtain ⟨_,d,r⟩ := h
  obtain ⟨_,m,n⟩ := p.join d
  exact ⟨_,m,r.red n⟩

theorem Observed.constArg (h : Observed (K ⬝ a)) : Observed a := by
  obtain ⟨_,p,c⟩ := h
  generalize eq : K ⬝ a = t at p
  induction p generalizing a with
  | refl =>
    cases eq
    cases c with
    | app _ d => exact ⟨_,.refl,d⟩
  | cons step _ ih =>
    cases eq
    cases step with
    | left g => cases g
    | right e => exact (ih c rfl).pre (.single e)

theorem Observed.pair (h : Observed (S ⬝ a ⬝ b)) : Observed a ∧ Observed b := by
  obtain ⟨_,p,c⟩ := h
  generalize eq : S ⬝ a ⬝ b = t at p
  induction p generalizing a b with
  | refl =>
    cases eq
    cases c with
    | app l r =>
      cases l with
      | app _ d => exact ⟨⟨_,.refl,d⟩,_,.refl,r⟩
  | cons step _ ih =>
    cases eq
    cases step with
    | right e =>
      obtain ⟨l,r⟩ := ih c rfl
      exact ⟨l,r.pre (.single e)⟩
    | left g =>
      cases g with
      | left e => cases e
      | right e =>
        obtain ⟨l,r⟩ := ih c rfl
        exact ⟨l.pre (.single e),r⟩

def body : E 4 := v 3 ◆ v 3 ◆ (v 2 ◆ v 0) ◆ (v 0 ◆ v 1)
def D := lam body ⬝ lam body
def program (a : T) := D ⬝ a ⬝ I

theorem closed (c : a.Closed true) : (program a).Closed true := by
  have d := lam_closed body ⟨⟨⟨trivial,trivial⟩,trivial,trivial⟩,trivial,trivial⟩
  exact ⟨⟨⟨d,d⟩,c⟩,rfl⟩

theorem update (s t x : T) : Red (D ⬝ s ⬝ t ⬝ x) (D ⬝ (s ⬝ x) ⬝ (x ⬝ t)) :=
  fire body (x4 (lam body) s t x)

/-- The unoptimized first pair of constants is S (K d) (K d). -/
theorem partialState (s t : T) :
    Red (D ⬝ s ⬝ t)
      (S ⬝ (S ⬝ (S ⬝ (K ⬝ lam body) ⬝ (K ⬝ lam body)) ⬝ (S ⬝ (K ⬝ s) ⬝ I))
        ⬝ (S ⬝ I ⬝ (K ⬝ t))) :=
  fire (bindOne body) (x3 (lam body) s t)

theorem history (s t : T) (l : List T) :
    ∃ u, Red (l.foldl T.app (D ⬝ s ⬝ t)) (D ⬝ l.foldl T.app s ⬝ u) := by
  induction l generalizing s t with
  | nil => exact ⟨_,.refl⟩
  | cons x l ih =>
    obtain ⟨_,p⟩ := ih (s ⬝ x) (x ⬝ t)
    exact ⟨_,(liftArgs (update s t x) l).trans p⟩

theorem safe (a : T) : Safe (program a) := by
  apply Register.noReply
  intro l
  obtain ⟨_,r⟩ := history a I l
  exact ⟨_,_,r.trans (partialState _ _)⟩

theorem keeps (live : Red w a) (store : Red b (program a)) : Keeps w b := by
  intro l h
  obtain ⟨_,r⟩ := history a I l
  have d := ((h.red (liftArgs store l)).red r).red (partialState _ _)
  exact d.pair.1.pair.2.pair.1.constArg.pre (liftArgs live l)

def selector (a e : T) := extra (extra I a) e

theorem pure (c : a.Closed true) (d : e.Closed true) : (selector a e).Closed true :=
  extra_closed (extra_closed rfl c) d

theorem select (a e z : T) : Red (selector a e ⬝ z) (z ⬝ a ⬝ e) :=
  (extra_red _ _ _).trans (((extra_red _ _ _).left _).trans
    (((show Red (I ⬝ z) z from .single (.i rfl)).left _).left _))

theorem live (a e : T) : Red (selector a e ⬝ K) a :=
  (select a e _).trans (.single .k)

theorem stored (a e : T) : Red (selector a e ⬝ (K ⬝ I)) e :=
  (select a e _).trans (.cons (.left .k) (.single (.i rfl)))

theorem outside (c : a.Closed true) (d : e.Closed true) (h : Red e (program a)) :
    ¬ Carrier.Passes (gate (selector a e)) ∧
    ¬ Carrier.Passes (Unary.system (selector a e)) := by
  have cs := pure c d
  have store := (stored a e).trans h
  have no := excludes (w := selector a e ⬝ K) (b := selector a e ⬝ (K ⬝ I))
    ⟨cs,trivial⟩ ⟨cs,trivial,rfl⟩ ((safe a).pre store)
    (keeps (live a e) store)
  exact ⟨no,fun g => no ((Carrier.arities cs).mpr g)⟩

end Presentation.Choice.Saved
