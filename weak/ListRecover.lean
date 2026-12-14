import ListDisplay

/-! Use the disjoint-square proof from ClockColors. The partial S and
K decompositions follow ClockBox, now at the address of the second list. -/
namespace ParallelInput
open WeakCL T RankProof Interval Interval.Sparse
open Clock (Round Run Black white blackRun erase forget fibers)
variable {a b c x y u v f : T} {m : Bool}

private theorem pair (p : Round m (S ⬝ a ⬝ b) y) :
    ∃ s t, y = S ⬝ s ⬝ t ∧ Round m a s ∧ Round m b t := by
  cases p with
  | refl => exact ⟨_,_,rfl,.refl,.refl⟩
  | app f r =>
    cases f with
    | refl => exact ⟨_,_,rfl,.refl,r⟩
    | app e l => cases e; exact ⟨_,_,rfl,l,r⟩

private theorem keep (p : Round m (K ⬝ u) y) :
    ∃ v, y = K ⬝ v ∧ Round m u v := by
  cases p with
  | refl => exact ⟨_,rfl,.refl⟩
  | app e r => cases e; exact ⟨_,rfl,r⟩

theorem survive (p : Run m (display a b c) y) :
    ∃ s t w, y = display s t w ∧ Run m b t := by
  generalize eq : display a b c = x at p
  induction p generalizing a b c with
  | refl => exact ⟨_,_,_,eq.symm,.refl⟩
  | cons e _ ih =>
    subst_vars
    obtain ⟨a',_,rfl,_,g⟩ := pair e
    obtain ⟨_,_,rfl,h,d⟩ := pair g
    obtain ⟨b',rfl,j⟩ := keep h
    obtain ⟨c',rfl,_⟩ := keep d
    obtain ⟨_,_,_,v,r⟩ := ih (a := a') (b := b') (c := c') rfl
    exact ⟨_,_,_,v,.cons j r⟩

def Output (x u : T) := Black u ∧ ∃ a c, Red x (display a u c)

private theorem stable (p : Red (display a u c) y) (h : Black u) :
    ∃ s w, y = display s u w := by
  obtain ⟨s,t,w,e,r⟩ := survive (white.mpr p)
  exact ⟨s,w,e.trans (congrArg (fun x => display s x w) (Clock.frozen h (white.mp r)))⟩

theorem Output.unique (p : Output x u) (q : Output x v) : u = v := by
  obtain ⟨h,_,_,g⟩ := p
  obtain ⟨j,_,_,r⟩ := q
  obtain ⟨_,l,t⟩ := g.join r
  obtain ⟨_,_,e⟩ := stable l h
  obtain ⟨_,_,d⟩ := stable t j
  have same := e.symm.trans d
  simp only [display,T.app.injEq] at same
  exact same.2.1.2.2

theorem recover {w : List T} (p : Red (input f y w) x) :
    ∃ z t, erase z = x ∧ Output z t ∧ Red (orbit f y w.length) (erase t) := by
  obtain ⟨_,r⟩ := expose f y w
  obtain ⟨z,g,e⟩ := Clock.liftPath p (liftInput f y w)
  obtain ⟨_,s,d⟩ := Clock.commute r g
  obtain ⟨_,_,_,rfl,h⟩ := survive s
  have path := forget h
  rw [Clock.erasePaint] at path
  exact ⟨_,_,e,⟨blackRun h (Clock.painted _),_,_,d⟩,path⟩

private theorem finiteOutput (z : T) :
    ∃ n, ∀ t, Output z t → erase t ∈ pool n := by
  by_cases g : ∃ t, Output z t
  · obtain ⟨u,d⟩ := g
    obtain ⟨n,h⟩ := covered (erase u)
    exact ⟨n,fun t q => q.unique d ▸ h⟩
  · exact ⟨0,fun _ q => (g ⟨_,q⟩).elim⟩

private theorem oneTree (x : T) :
    ∃ n, ∀ z t, erase z = x → Output z t → erase t ∈ pool n := by
  obtain ⟨l,d⟩ := fibers x
  obtain ⟨n,h⟩ := Whole.uniform l (fun z n => ∀ t, Output z t → erase t ∈ pool n)
    (fun _ _ _ e p t q => pool_mono e (p t q)) finiteOutput
  exact ⟨n,fun _ _ e g => h _ (d _ e) _ g⟩

theorem finiteExits (exits : List T) :
    ∃ n, ∀ {f y w x}, x ∈ exits → Red (input f y w) x →
      ∃ t ∈ pool n, Red (orbit f y w.length) t := by
  obtain ⟨n,h⟩ := Whole.uniform exits
    (fun x n => ∀ z t, erase z = x → Output z t → erase t ∈ pool n)
    (fun _ _ _ l p z t e g => pool_mono l (p z t e g)) oneTree
  refine ⟨n,?_⟩
  intro f y w x m r
  obtain ⟨_,_,e,p,d⟩ := recover r
  exact ⟨_,h _ m _ _ e p,d⟩

/-- Proposition 31.4 for the actual branch, including extraction from
any path to a finite exit. The arity and the input terms are arbitrary. -/
theorem sourceBound (hf : Retains f) (b : Nat) (exits : List T) :
    ∃ n, ∀ {y w x}, Source b y → (∀ a ∈ w, Source b a) →
      x ∈ exits → Red (input f y w) x → Source n (input f y w) := by
  obtain ⟨c,h⟩ := finiteExits exits
  obtain ⟨k,m⟩ := covered (branch f)
  let a := max (max b c) k
  have mb : b ≤ a := by unfold a; omega
  have mc : c ≤ a := by unfold a; omega
  have mp : branch f ∈ pool a := pool_mono (Nat.le_max_right ..) m
  have md : program f ∈ pool a := (children (children mp).1).2
  obtain ⟨n,g⟩ := listBound (twoLists f) hf a mp md (children md).2
  refine ⟨n,?_⟩
  intro y w x q t e r
  obtain ⟨_,d,l⟩ := h e r
  exact g (q.mono mb) (fun v j => (t v j).mono mb) l (pool_mono mc d)

end ParallelInput
