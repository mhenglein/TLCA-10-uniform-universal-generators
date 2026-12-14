import ListClasses

/-! Turn simultaneous information at a single length into a bound on
every shorter word. Then apply the converse for spine profiles to the
two lists, assuming the update computation and the extracted exit. -/
namespace ParallelInput
open WeakCL T RankProof Interval Interval.Sparse

variable {b c m n i j : Nat} {p d f x y t u : T}

theorem GoodAt.up (h : GoodAt b c x i) (l : c ≤ m) : GoodAt b m x i :=
  fun t q => Interval.up (h t q) l

theorem GoodAt.start (h : GoodAt b c x i) (e : Conv y x) : GoodAt b c y i :=
  fun t q => h t (q.start e)

theorem uniformClasses (b c : Nat) :
    ∃ m, ∀ {x}, Rep b x → ∀ i j, i ≤ j → GoodAt b c x j → GoodAt b m x i := by
  obtain ⟨m,h⟩ := Whole.uniform (pool b)
    (fun x m => x ∈ pool b → ∀ i j, i ≤ j → GoodAt b c x j → GoodAt b m x i)
    (fun _ _ _ l p v i j e g => (p v i j e g).up l) fun x => by
      by_cases q : x ∈ pool b
      · obtain ⟨n,g⟩ := goodPrefixes (Represented.mem q) c
        exact ⟨n,fun _ => g⟩
      · exact ⟨0,fun v => (q v).elim⟩
  refine ⟨m,?_⟩
  rintro x ⟨v,r,e⟩ i j l g
  exact (h v r r i j l (g.start e.symm)).start e

/-- The letter pool and the pool of literal exits are fixed before
the initial term, the length and the word. Only the second of the two
lists needs to consist of copies of the chosen term. -/
theorem allWords (b : Nat) :
    ∃ m, ∀ {x f t i j}, Rep b x → Retains f → Red (orbit f x j) t → t ∈ pool b →
      i ≤ j → GoodAt b m x i := by
  obtain ⟨c,h⟩ := Whole.uniform (pool b)
    (fun t c => b + nodes t ≤ c) (fun _ _ _ l e => Nat.le_trans e l)
    (fun _ => ⟨_,Nat.le_refl _⟩)
  obtain ⟨m,g⟩ := uniformClasses b c
  exact ⟨m,fun s hf r e l => g s _ _ l ((atExit hf r e).up (h _ e))⟩

theorem classes.word (q : classes b x n y) (as : List T)
    (l : ∀ a ∈ as, Rep b a) :
    classes b x (n + as.length) (as.foldl T.app y) := by
  induction as generalizing y n with
  | nil => exact q
  | cons a as ih =>
    rw [List.length_cons,show n + (as.length+1) = n+1 + as.length by omega]
    exact ih (q.letter (l _ List.mem_cons_self))
      (fun z h => l z (List.mem_cons_of_mem _ h))

theorem classes.orbit (q : classes b x n y) (l : Rep b f) (i : Nat) :
    classes b x (n+i) (Interval.Sparse.orbit f y i) := by
  induction i with
  | zero => exact q
  | succ _ ih => exact ih.letter l

/-- Abstract only the forward update computation (17). -/
def Computes (p d f : T) :=
  ∀ x (as : List T), Red (as.foldl T.app (p ⬝ x))
    (d ⬝ as.foldl T.app x ⬝ orbit f x as.length)

theorem wordClass (g : Computes p d f) (s : Rep b d) (l : Rep b f)
    (w : List T) (hw : ∀ a ∈ w, Rep b a) (e : GoodAt b c x w.length) :
    Rep (max b c + 2) (w.foldl T.app (p ⬝ x)) := by
  have init : classes b x 0 x := Conv.refl _
  have a := init.word w hw
  have z := init.orbit l w.length
  rw [Nat.zero_add] at a z
  exact Represented.conv
    (appRep (appRep (up s (Nat.le_max_left b c)) (up (e _ a) (Nat.le_max_right ..)))
      (up (e _ z) (Nat.le.step (Nat.le_max_right ..)))) (g x w).conv

private theorem profiles (r : Profile n x) (w : List T)
    (s : ∀ a ∈ w, Source n a)
    (h : ∀ us vs : List T, us ++ vs = w → Rep n (us.foldl T.app x)) :
    Profile n (w.foldl T.app x) := by
  induction w generalizing x with
  | nil => exact r
  | cons a w ih =>
    have e : Rep n (x ⬝ a) := h [a] w rfl
    exact ih ⟨e,r,s _ List.mem_cons_self⟩
      (fun u g => s _ (List.mem_cons_of_mem _ g))
      (fun us vs eq => h (a :: us) vs (congrArg (a :: ·) eq))

private theorem fromPool (m : p ∈ pool b) : Profile b p := by
  induction p with
  | app _ _ l _ =>
    exact ⟨Represented.mem m,l (children m).1,Source.ofMem (children m).2⟩
  | _ => exact Represented.mem m

theorem listBound (g : Computes p d f) (h : Retains f) (b : Nat)
    (mp : p ∈ pool b) (md : d ∈ pool b) (mf : f ∈ pool b) :
    ∃ n, ∀ {x : T} {w : List T} {t : T}, Source b x → (∀ a ∈ w, Source b a) →
      Red (orbit f x w.length) t → t ∈ pool b →
      Source n (w.foldl T.app (p ⬝ x)) := by
  obtain ⟨c,all⟩ := allWords b
  let m := max b c + 2
  have bm : b ≤ m := by unfold m; omega
  obtain ⟨n,hp⟩ := profileBound m
  refine ⟨n,?_⟩
  intro x w t sx sw r mt
  apply hp
  have base : Profile m (p ⬝ x) :=
    ⟨up (appRep (Represented.mem mp) sx.rep) (by unfold m; omega),
      fromPool (pool_mono bm mp),sx.mono bm⟩
  apply profiles base w (fun a e => (sw a e).mono bm)
  intro us vs e
  have l : us.length ≤ w.length := by rw [← e,List.length_append]; omega
  apply wordClass g (Represented.mem md) (Represented.mem mf) us _
    (all sx.rep h r mt l)
  intro a v
  exact (sw a (e ▸ List.mem_append_left vs v)).rep

end ParallelInput
