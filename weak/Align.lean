import Observation

namespace Shield
open WeakCL T

/-- Compare spines down to the selected deletion, if any. Below it
    there need only be a move between the two retained subterms. -/
inductive MatchUp (R : T → T → Prop) : T → T → Prop
  | atomK : MatchUp R K K
  | atomS : MatchUp R S S
  | atomI : MatchUp R I I
  | var {i} : MatchUp R (.var i) (.var i)
  | app {x y a b} : ¬ Cut x a → ¬ Cut y b → MatchUp R x y → R a b →
      MatchUp R (x ⬝ a) (y ⬝ b)
  | stop {x y a b} : Cut x a → Cut y b → R x y → R a b →
      MatchUp R (x ⬝ a) (y ⬝ b)

abbrev Sync (b : Nat) := MatchUp (Move b)
variable {R : T → T → Prop} {x y z u v a b c : T} {P Q : T → Prop}
variable {n L k i : Nat} {f : Rank}

namespace MatchUp

theorem flip (d : MatchUp R x y) : MatchUp (fun p q => R q p) y x := by
  induction d with
  | atomS => exact .atomS
  | atomK => exact .atomK
  | atomI => exact .atomI
  | var => exact .var
  | app p q _ a ih => exact .app q p ih a
  | stop p q g a => exact .stop q p g a

theorem split (d : MatchUp R (x ⬝ a) y) (h : ¬ Cut x a) :
    ∃ u v, y = u ⬝ v ∧ ¬ Cut u v ∧ MatchUp R x u ∧ R a v := by
  cases d with
  | stop p => exact (h p).elim
  | app _ q r a => exact ⟨_,_,rfl,q,r,a⟩

theorem partialApp (d : MatchUp R (x ⬝ a) y) (h : ¬ Dark x) :
    ∃ u v, y = u ⬝ v ∧ MatchUp R x u ∧ R a v := by
  obtain ⟨u,v,rfl,_,g,r⟩ := d.split (fun t => h t.1.dark)
  exact ⟨u,v,rfl,g,r⟩

theorem head (d : MatchUp R x y) (h : Turn x u)
    (ap : ∀ ⦃x y a b⦄, R x y → R a b → R (x ⬝ a) (y ⬝ b)) :
    ∃ v, Turn y v ∧ R u v := by
  induction h generalizing y with
  | k =>
    obtain ⟨_,_,rfl,e,_⟩ := d.partialApp notK1
    obtain ⟨_,_,rfl,e,a⟩ := e.partialApp notK
    cases e
    exact ⟨_,.k trivial trivial,a⟩
  | s =>
    obtain ⟨_,_,rfl,e,c⟩ := d.partialApp notS2
    obtain ⟨_,_,rfl,e,b⟩ := e.partialApp notS1
    obtain ⟨_,_,rfl,e,a⟩ := e.partialApp notS
    cases e
    exact ⟨_,.s trivial trivial trivial,ap (ap a c) (ap b c)⟩
  | i =>
    obtain ⟨_,_,rfl,e,a⟩ := d.partialApp notI
    cases e
    exact ⟨_,.i trivial,a⟩
  | drop t =>
    cases d with
    | stop _ q r _ => exact ⟨_,.drop q trivial,r⟩
    | app p => exact (p t).elim
  | left no _ ih =>
    obtain ⟨_,_,rfl,t,g,a⟩ := d.split no
    obtain ⟨_,f,r⟩ := ih g
    exact ⟨_,.left t f,ap r a⟩

theorem hit (d : MatchUp R x y) (h : Hit P k x)
    (keep : ∀ ⦃x y⦄, R x y → P x → Q y) : Hit Q k y := by
  induction h generalizing y with
  | k p =>
    obtain ⟨_,_,rfl,e,b⟩ := d.partialApp notK1
    obtain ⟨_,_,rfl,e,a⟩ := e.partialApp notK
    cases e
    exact .k (p.imp (keep a) (keep b))
  | s p =>
    obtain ⟨_,_,rfl,e,c⟩ := d.partialApp notS2
    obtain ⟨_,_,rfl,e,b⟩ := e.partialApp notS1
    obtain ⟨_,_,rfl,e,a⟩ := e.partialApp notS
    cases e
    exact .s (p.imp (keep a) (Or.imp (keep b) (keep c)))
  | i p =>
    obtain ⟨_,_,rfl,e,a⟩ := d.partialApp notI
    cases e
    exact .i (keep a p)
  | drop t p =>
    cases d with
    | stop _ q _ a => exact .drop q (keep a p)
    | app no => exact (no t).elim
  | left no _ ih =>
    obtain ⟨_,_,rfl,t,g,_⟩ := d.split no
    exact .left t (ih g)

theorem pending (d : MatchUp R x y) (h : Wait P k x)
    (keep : ∀ ⦃x y⦄, R x y → P x → Q y) : Wait Q k y := by
  induction h generalizing y with
  | here p =>
    cases d with
    | app _ _ _ a | stop _ _ _ a => exact .here (keep a p)
  | left no _ ih =>
    obtain ⟨_,_,rfl,t,g,_⟩ := d.split no
    exact .left t (ih g)

end MatchUp

theorem same (n : Nat) (t : T) : Sync n t t := by
  induction t with
  | K => exact .atomK
  | S => exact .atomS
  | I => exact .atomI
  | var => exact .var
  | app x a ih _ =>
    by_cases h : Cut x a
    · exact .stop h h .refl .refl
    · exact .app h h ih .refl

theorem related (d : Sync n x y) : Move n x y := by
  induction d with
  | app _ _ _ a ih => exact .app ih a
  | stop _ _ f a => exact .app f a
  | _ => exact .refl

theorem skipsLeft (p : Star (Skip n) x y) (h : ¬ Cut x a) :
    Star (Skip n) (x ⬝ a) (y ⬝ a) ∧ ¬ Cut y a := by
  induction p with
  | refl => exact ⟨.refl,h⟩
  | cons e _ ih =>
    obtain ⟨r,t⟩ := ih (fun u => h ⟨(e.wave.tail (by decide)).mpr u.1,u.2⟩)
    exact ⟨.cons (.left h e) r,t⟩

theorem expose (m : Move n x y) : ∃ t, Star (Skip n) x t ∧ Sync n t y := by
  induction m with
  | refl => exact ⟨_,.refl,same ..⟩
  | k p q => exact ⟨_,.single (.k p q),same ..⟩
  | s p q r => exact ⟨_,.single (.s p q r),same ..⟩
  | i p => exact ⟨_,.single (.i p),same ..⟩
  | drop t p => exact ⟨_,.single (.drop t p),same ..⟩
  | @app x y a b r s ih _ =>
    by_cases h : Cut x a
    · exact ⟨_,.refl,.stop h ((r.cut s).mp h) r s⟩
    obtain ⟨_,p,d⟩ := ih
    obtain ⟨w,t⟩ := skipsLeft p h
    exact ⟨_,w,.app t (fun g => h ((r.cut s).mpr g)) d s⟩

theorem focusKeep (s : Safe f n L) (le : L ≤ i) (m : Move n x y)
    (p : Focus (f.test i) k x) : Focus (f.test i) k y := by
  obtain ⟨t,path,sync⟩ := expose m
  have g : Focus (f.test i) k t := by
    clear sync m
    induction path with
    | refl => exact p
    | cons e _ ih =>
      have low := e.low s le (k := k)
      exact ih (.inr ((Or.resolve_left p low).step e.head low))
  exact g.imp (fun h => sync.hit h (s.keep i le)) (fun h => sync.pending h (s.keep i le))

end Shield
