import HeadBound

/-!
A term on its way to a chosen head exposure may be copied, erased
or reduced internally. If its head path finishes, an arbitrary part
of the exposure may already have been reduced, even its root.
-/
namespace Observation
open WeakCL T
variable {x y z u v a b c d : T}

private theorem splitRound (p : Dev AnyRule x y) :
    Spine (Dev AnyRule) x y ∨ ∃ w, Head x w ∧ Dev AnyRule w y := by
  induction p with
  | refl =>
    left
    rename_i t
    induction t with
    | app _ _ l _ => exact .app l .refl
    | _ => constructor
  | app _ e ih _ =>
    rcases ih with h | ⟨_,h,r⟩
    · exact .inl (.app h e)
    · exact .inr ⟨_,.left h,.app r e⟩
  | k => exact .inr ⟨_,.k,.refl⟩
  | s => exact .inr ⟨_,.s,.refl⟩
  | i => exact .inr ⟨_,.i,.refl⟩

theorem project (p : Heads x u) (e : Dev AnyRule x y) :
    ∃ w, Heads y w ∧ Dev AnyRule u w := by
  induction p generalizing y with
  | refl => exact ⟨_,.refl,e⟩
  | cons h _ ih =>
    rcases splitRound e with s | ⟨_,g,r⟩
    · obtain ⟨_,h',e'⟩ := s.head h (fun _ _ _ _ l r => .app l r)
      obtain ⟨_,p',d'⟩ := ih e'
      exact ⟨_,.cons h' p',d'⟩
    · cases h.det g
      exact ih r

/-- One occurrence suffices. Iterating replacement covers several. -/
inductive Around : (T → T) → Prop where
  | hole : Around id
  | left {f t} : Around f → Around (fun a => f a ⬝ t)
  | right {f t} : Around f → Around (fun a => t ⬝ f a)

theorem Around.comp {f g} (p : Around f) (q : Around g) : Around (fun a => f (g a)) := by
  induction p with
  | hole => exact q
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem Around.red {f} (p : Around f) (r : Red x y) : Red (f x) (f y) := by
  induction p with
  | hole => exact r
  | left _ ih => exact ih.app .refl
  | right _ ih => exact Steps.app .refl ih

/-- Transfer successful tests at the single, literal target v. -/
def Le (v x y : T) := ∀ ⦃f⦄, Around f → Red (f x) v → Red (f y) v

theorem Le.refl (v x) : Le v x x := fun _ _ h => h

theorem Le.trans (p : Le v x y) (q : Le v y z) : Le v x z :=
  fun _ f h => q f (p f h)

theorem Le.back (r : Red x y) : Le v y x :=
  fun _ f h => (f.red r).trans h

theorem Le.map {g} (p : Le v x y) (q : Around g) : Le v (g x) (g y) :=
  fun _ f => p (f.comp q)

theorem Le.app (p : Le v a b) (q : Le v c d) : Le v (a ⬝ c) (b ⬝ d) :=
  (p.map (.left .hole)).trans (q.map (.right .hole))

/-- A literal subterm, with no reduction in this predicate. -/
inductive Part : T → T → Prop where
  | same {t} : Part t t
  | left {t x y} : Part (x ⬝ y) t → Part x t
  | right {t x y} : Part (x ⬝ y) t → Part y t

variable {X H Y : T}

/-- An unfinished copy of X is represented by the unchanged Y.
    After finishing, we use ordinary contextual transfer instead. -/
inductive Mask (X H Y : T) : T → T → Prop where
  | same {t} : Mask X H Y t t
  | app {a b c d : T} : Mask X H Y a b → Mask X H Y c d → Mask X H Y (a ⬝ c) (b ⬝ d)
  | wait {s r w} : Red X s → Head s r → Heads r w → Red H w → Mask X H Y s Y

private theorem Mask.split (p : Mask X H Y (a ⬝ b) u) :
    (∃ c d, u = c ⬝ d ∧ Mask X H Y a c ∧ Mask X H Y b d) ∨
      (∃ r, Head (a ⬝ b) r) := by
  cases p with
  | same => exact .inl ⟨_,_,rfl,.same,.same⟩
  | app p q => exact .inl ⟨_,_,rfl,p,q⟩
  | wait _ h => exact .inr ⟨_,h⟩

private theorem Mask.finish (p : Mask X H Y x y)
    (exit : ∀ t, Part t v → Red X t → Red Y t) (sub : Part x v) : Red y x := by
  induction p with
  | same => exact .refl
  | app _ _ l r => exact (l (.left sub)).app (r (.right sub))
  | wait g => exact exit _ sub g

private theorem Mask.step (release : Le v H Y) (e : Step true x z) (p : Mask X H Y x y) :
    ∃ u, Mask X H Y z u ∧ Le v u y := by
  induction p generalizing z with
  | same => exact ⟨_,.same,Le.back (.single e)⟩
  | wait r h path endPath =>
    obtain ⟨_,heads,dev⟩ := project (.cons h path) e.dev
    cases heads with
    | cons g rest =>
      exact ⟨_,.wait (r.trans (.single e)) g rest (endPath.trans dev.red),Le.refl ..⟩
    | refl =>
      exact ⟨_,.same,(Le.back (endPath.trans dev.red)).trans release⟩
  | app l r left right =>
    cases e with
    | left d =>
      obtain ⟨_,p',c⟩ := left d
      exact ⟨_,.app p' r,c.app (Le.refl ..)⟩
    | right d =>
      obtain ⟨_,p',c⟩ := right d
      exact ⟨_,.app l p',(Le.refl ..).app c⟩
    | i =>
      cases l with
      | same => exact ⟨_,r,Le.back (.single (.i rfl))⟩
      | wait _ h => cases h
    | k =>
      rcases l.split with ⟨_,_,rfl,k,f⟩ | ⟨_,h⟩
      · cases k with
        | same => exact ⟨_,f,Le.back (.single .k)⟩
        | wait _ h => cases h
      · cases h with | left g => cases g
    | s =>
      rcases l.split with ⟨_,_,rfl,s,g⟩ | ⟨_,h⟩
      · rcases s.split with ⟨_,_,rfl,k,f⟩ | ⟨_,h⟩
        · cases k with
          | same => exact ⟨_,.app (.app f r) (.app g r),Le.back (.single .s)⟩
          | wait _ h => cases h
        · cases h with | left e => cases e
      · cases h with | left e => cases e with | left a => cases a

private theorem Mask.transfer (release : Le v H Y)
    (exit : ∀ t, Part t v → Red X t → Red Y t) (r : Red x v) (p : Mask X H Y x y) : Red y v := by
  suffices ∀ {z}, Red x z → z = v → ∀ {w}, Mask X H Y x w → Red w v from this r rfl p
  clear p r
  intro z path
  induction path with
  | refl =>
    intro eq w h
    subst_vars
    exact h.finish exit .same
  | cons e _ ih =>
    intro eq w h
    obtain ⟨_,g,c⟩ := h.step release e
    exact c .hole (ih eq g)

theorem replace (h : Heads X H) (release : Le v H Y)
    (exit : ∀ t, Part t v → Red X t → Red Y t) : Le v X Y := by
  cases h with
  | refl => exact release
  | cons first rest =>
    intro f ctx path
    apply Mask.transfer release exit path
    clear path
    induction ctx with
    | hole => exact .wait .refl first rest .refl
    | left _ ih => exact .app ih .same
    | right _ ih => exact .app .same ih

end Observation
