import HeadChoice

/-! Simulate a nullary choice by leaving Z in place until the first
    application that needs the chosen term. -/
namespace Presentation.Choice.Delay
open WeakCL Four Splice Response
abbrev z : U := .sym 3
variable {m : T} {a b c t u v w : U}

def Pure (t : U) := (view t).Closed true

theorem closed (h : Pure t) : t.Closed := by
  induction t with
  | param => cases h
  | sym => trivial
  | app _ _ l r => exact ⟨l h.1,r h.2⟩

private theorem ground (h : m.Closed true) : ∀ d ∈ alternatives m, d.Closed true := by
  intro d g
  simp only [alternatives,List.mem_cons,List.not_mem_nil,or_false] at g
  rcases g with rfl|rfl
  · exact ⟨h,trivial⟩
  · exact ⟨h,trivial,rfl⟩

/-- Each box has an ordinary, closed interior and an unapplied Z as its image. -/
inductive Rel (m : T) : U → U → Prop
  | sym (n) : Rel m (.sym n) (.sym n)
  | param (n) : Rel m (.param n) (.param n)
  | app {a b u v : U} : Rel m a u → Rel m b v → Rel m (a ◇ b) (u ◇ v)
  | box {t : U} {d : T} : d ∈ alternatives m → Red d (view t) → Pure t → Rel m t z

theorem same (m : T) (t : U) : Rel m t t := by
  induction t with
  | sym n => exact .sym _
  | param n => exact .param _
  | app _ _ l r => exact .app l r

theorem openBox {d : T} (e : d ∈ alternatives m) (q : Red d (view t))
    (h : Pure t) (x : U) : Path (Unary.system m) (z ◇ x) (t ◇ x) := by
  let R := Unary.system m
  have mem : (put d ◇ .param (0 : Fin 1)) ∈ R.bodies 3 := by
    rw [Unary.rules]
    simp only [alternatives,List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with rfl|rfl
    · exact .head _
    · exact .tail _ (.head _)
  have p := Step.fire (R := R) 3 (fun _ => x) mem
  change Step R (z ◇ x) (subst (fun _ : Fin 1 => x) (put d ◇ .param 0)) at p
  rw [subst,subst_put] at p
  have r := ordinaryUnary m q
  rw [put_view t (closed h)] at r
  exact .cons p (pair r .refl)

/-- Expose one application, using only the first argument outside it. -/
theorem split (p : Rel m (a ◇ b) v) (x : U) :
    ∃ l r, Path (Unary.system m) (v ◇ x) (l ◇ r ◇ x) ∧ Rel m a l ∧ Rel m b r := by
  cases p with
  | app l r => exact ⟨_,_,.refl,l,r⟩
  | box e q h => exact ⟨_,_,openBox e q h x,same _ _,same _ _⟩

theorem atom {j : Fin 4} (p : Rel m (.sym j) v) (x : U) :
    Path (Unary.system m) (v ◇ x) (.sym j ◇ x) := by
  cases p with
  | sym => exact .refl
  | box e q h => exact openBox e q h x

private theorem inside {d : T} (h : m.Closed true) (e : d ∈ alternatives m)
    (q : Red d (view t)) (g : Pure t) (s : Step (gate m) t u) :
    ∃ w, Path (Unary.system m) z w ∧ Rel m u w := by
  obtain ⟨f,c⟩ := Inert.pureStep (viewStep (ground h) s) g
  exact ⟨_,.refl,.box e (q.trans (.single f)) c⟩

private theorem fireK (h : m.Closed true) (p : Rel m (k ◇ a ◇ b) v)
    (d : Step (gate m) (k ◇ a ◇ b) a) :
    ∃ w, Path (Unary.system m) v w ∧ Rel m a w := by
  cases p with
  | box e q g => exact inside h e q g d
  | @app _ _ _ b' f g =>
    obtain ⟨_,_,l,n,r⟩ := split f b'
    exact ⟨_,l.trans ((pair (atom n _) .refl).trans ((unaryBasis m).K _ _)),r⟩

private theorem fireS (h : m.Closed true) (p : Rel m (s ◇ a ◇ b ◇ c) v)
    (d : Step (gate m) (s ◇ a ◇ b ◇ c) (a ◇ c ◇ (b ◇ c))) :
    ∃ w, Path (Unary.system m) v w ∧ Rel m (a ◇ c ◇ (b ◇ c)) w := by
  cases p with
  | box e q g => exact inside h e q g d
  | @app _ _ _ c' f g =>
    obtain ⟨_,b',l,n,r⟩ := split f c'
    obtain ⟨_,_,l',n',r'⟩ := split n b'
    refine ⟨_,l.trans ((pair l' .refl).trans ?_),.app (.app r' g) (.app r g)⟩
    exact (pair (pair (atom n' _) .refl) .refl).trans ((unaryBasis m).S _ _ _)

private theorem fireI (h : m.Closed true) (p : Rel m (i ◇ a) v)
    (d : Step (gate m) (i ◇ a) a) :
    ∃ w, Path (Unary.system m) v w ∧ Rel m a w := by
  cases p with
  | box e q g => exact inside h e q g d
  | app f g => exact ⟨_,(atom f _).trans ((unaryBasis m).I _),g⟩

theorem advance (h : m.Closed true) (e : Step (gate m) t u) (p : Rel m t v) :
    ∃ w, Path (Unary.system m) v w ∧ Rel m u w := by
  induction e generalizing v with
  | left d ih =>
    cases p with
    | box l q g => exact inside h l q g (.left d)
    | app f g =>
      obtain ⟨_,l,n⟩ := ih f
      exact ⟨_,pair l .refl,.app n g⟩
  | right d ih =>
    cases p with
    | box l q g => exact inside h l q g (.right d)
    | app f g =>
      obtain ⟨_,l,n⟩ := ih g
      exact ⟨_,pair .refl l,.app f n⟩
  | @fire j xs r mem =>
    cases j using Fin.cases with
    | zero =>
      have eq : r = kBody := List.mem_singleton.mp mem
      cases eq
      exact fireK h p (.fire (R := gate m) 0 xs mem)
    | succ j => cases j using Fin.cases with
      | zero =>
        have eq : r = sBody := List.mem_singleton.mp mem
        cases eq
        exact fireS h p (.fire (R := gate m) 1 xs mem)
      | succ j => cases j using Fin.cases with
        | zero =>
          have eq : r = iBody := List.mem_singleton.mp mem
          cases eq
          exact fireI h p (.fire (R := gate m) 2 xs mem)
        | succ j =>
          have eq : j = 0 := Subsingleton.elim ..
          cases eq
          change r ∈ (alternatives m).map put at mem
          obtain ⟨d,g,rfl⟩ := List.mem_map.mp mem
          rw [subst_put]
          change Rel m z v at p
          cases p with
          | box _ _ c => cases c
          | sym =>
            have f := view_put (ground h _ g)
            exact ⟨_,.refl,.box g (by rw [f]; exact .refl)
              (by unfold Pure; rw [f]; exact ground h _ g)⟩

theorem project (h : m.Closed true) (q : Path (gate m) t u) (p : Rel m t v) :
    ∃ w, Path (Unary.system m) v w ∧ Rel m u w := by
  induction q generalizing v with
  | refl => exact ⟨_,.refl,p⟩
  | cons e _ ih =>
    obtain ⟨_,l,r⟩ := advance h e p
    obtain ⟨_,a,b⟩ := ih r
    exact ⟨_,l.trans a,b⟩

theorem keep {j : Nat} (p : Rel m t v) (e : Avoids j t) : Avoids j v := by
  induction p with
  | app _ _ l r => exact ⟨l e.1,r e.2⟩
  | param => exact e
  | sym | box => trivial

private theorem head {xs : List U} (e : ¬ Pure t) (p : Rel m (spine t xs) v) :
    ∃ u ys, Rel m t u ∧ v = spine u ys ∧ ys.length = xs.length := by
  induction xs generalizing t with
  | nil => exact ⟨_,[],p,rfl,rfl⟩
  | cons a xs ih =>
    obtain ⟨_,ys,f,rfl,len⟩ := ih (t := t ◇ a) (fun h => e h.1) p
    cases f with
    | box _ _ h => exact (e h.1).elim
    | @app _ _ _ b l _ => exact ⟨_,b :: ys,l,rfl,congrArg Nat.succ len⟩

/-- The source and response are unchanged. The arguments can change. -/
theorem response (h : m.Closed true) {j : Nat} {xs : List U}
    (q : Path (gate m) t (spine (p j) xs)) :
    ∃ ys, Path (Unary.system m) t (spine (p j) ys) ∧ ys.length = xs.length := by
  obtain ⟨v,r,g⟩ := project h q (same _ _)
  obtain ⟨_,ys,l,rfl,len⟩ := head (by intro e; cases e) g
  cases l with
  | box _ _ e => cases e
  | param => exact ⟨ys,r,len⟩

theorem forget (q : Path (Unary.system m) t u) : Path (gate m) t u :=
  q.map id (fun e => Unary.refines e)

theorem clash (h : m.Closed true) : Clash (gate m) ↔ Clash (Unary.system m) := by
  constructor
  · rintro ⟨t,j,k,xs,ys,q,r,a⟩
    obtain ⟨_,l,b⟩ := response h q
    obtain ⟨_,n,c⟩ := response h r
    exact ⟨_,_,_,_,_,l,n,by rwa [b,c]⟩
  · rintro ⟨t,j,k,xs,ys,q,r,a⟩
    exact ⟨_,_,_,_,_,forget q,forget r,a⟩

theorem loss (h : m.Closed true) : Loss (gate m) ↔ Loss (Unary.system m) := by
  constructor
  · rintro ⟨t,u,j,xs,q,r,a⟩
    obtain ⟨_,l,_⟩ := response h q
    obtain ⟨_,n,b⟩ := project h r (same _ _)
    exact ⟨_,_,_,_,l,n,keep b a⟩
  · rintro ⟨t,u,j,xs,q,r,a⟩
    exact ⟨_,_,_,_,forget q,forget r,a⟩

theorem tests (h : m.Closed true) :
    (Bare (gate m) ↔ Bare (Unary.system m)) ∧
    (Cert (gate m) ↔ Cert (Unary.system m)) := by
  obtain ⟨l,r,a,b⟩ := switchTests m
  exact ⟨l.symm.trans ((clash h).trans r),a.symm.trans ((loss h).trans b)⟩

theorem frozen (m : T) {v : U} (q : Path (Unary.system m) z v) : v = z := by
  cases q with
  | refl => rfl
  | cons e _ =>
    generalize eq : z = u at e
    have no : ∀ (j : Fin 4) (xs : Fin ((Unary.system m).arity j) → U),
        z ≠ applyAll Tree.app (.sym j) xs := by
      intro j xs
      cases j using Fin.cases with
      | zero => intro h; cases h
      | succ j => cases j using Fin.cases with
        | zero => intro h; cases h
        | succ j => cases j using Fin.cases with
          | zero => intro h; cases h
          | succ j => intro h; cases h
    cases e with
    | left | right => cases eq
    | fire j xs _ => exact (no j xs eq).elim

theorem literal :
    Path (gate T.I) z k ∧ ¬ Path (Unary.system T.I) z k := by
  exact ⟨.cons (putStep (.pick (.head _))) (ordinaryGate T.I (.single (.i rfl))),
    fun e => by have h := frozen _ e; cases h⟩

end Presentation.Choice.Delay
