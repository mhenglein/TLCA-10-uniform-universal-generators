import ListRetention

/-! A bounded exit before replacement gives a bounded exit afterwards.
Measure a tree by the number of pieces from the chosen pool. This
allows an entire replacement, even a reducible one, to count as one. -/
namespace ParallelInput
open WeakCL T RankProof Interval

inductive Pieces (b : Nat) : Nat → T → Prop where
  | one {x} : x ∈ pool b → Pieces b 1 x
  | app {m n x y} : Pieces b m x → Pieces b n y → Pieces b (m+n) (x ⬝ y)

def Fits (b n : Nat) (y : T) := ∃ z, Red y z ∧ ∃ m, m ≤ n ∧ Pieces b m z

variable {b n k : Nat} {f x y u v z a t : T} {xs ys vs : List T}

theorem Pieces.pos (p : Pieces b n x) : 0 < n := by
  induction p with
  | one _ => exact Nat.zero_lt_one
  | app _ _ l r => omega

theorem Pieces.bound (p : Pieces b n x) : x ∈ pool (b+n) := by
  induction p with
  | one m => exact pool_mono (Nat.le_succ b) m
  | app l r ih jh =>
    have := l.pos
    have := r.pos
    apply pool_mono _ (poolApp (pool_mono (Nat.le_max_left ..) ih)
      (pool_mono (Nat.le_max_right ..) jh))
    omega

theorem Fits.app (p : Fits b n x) (q : Fits b k y) : Fits b (n+k) (x ⬝ y) := by
  obtain ⟨_,r,m,l,g⟩ := p
  obtain ⟨_,s,j,h,d⟩ := q
  exact ⟨_,r.app s,m+j,Nat.add_le_add l h,.app g d⟩

theorem Fits.one (h : x ∈ pool b) : Fits b 1 x := ⟨_,.refl,1,Nat.le_refl _,.one h⟩

theorem Fits.up (p : Fits b n x) (l : n ≤ k) : Fits b k x := by
  obtain ⟨_,r,_,a,g⟩ := p
  exact ⟨_,r,_,Nat.le_trans a l,g⟩

theorem Fits.before (r : Red x y) (h : Fits b n y) : Fits b n x := by
  obtain ⟨_,s,g⟩ := h
  exact ⟨_,r.trans s,g⟩

private theorem fromHead (e : Head x y) : Step true x y := by
  induction e with
  | k => exact .k
  | s => exact .s
  | i => exact .i rfl
  | left _ ih => exact .left ih

private theorem fromSpine (s : Spine Red x y) : Red x y := by
  induction s with
  | app _ e ih => exact ih.app e
  | _ => exact .refl

private def Prior (f : T) (b n : Nat) :=
  ∀ {x y u}, nodes u < n → Pair f b x y → Red x u → u ∈ pool b → Fits b (nodes u) y

private theorem collect (ih : Prior f b n) (p : Pairs f b xs ys) (r : Paths xs vs)
    (h : ∀ u ∈ vs, u ∈ pool b) (l : weight vs < n) (m : a ∈ pool b) :
    Fits b (1+weight vs) (stack ys a) := by
  induction p generalizing vs with
  | nil => cases r; exact Fits.one m
  | cons q _ rec =>
    cases r with
    | @cons _ u _ us e d =>
      change weight us + nodes u < n at l
      have g := rec d (fun v hv => h v (List.mem_cons_of_mem _ hv)) (by omega)
      have z := ih (by omega : nodes u < n) q e (h _ List.mem_cons_self)
      rw [weight,← Nat.add_assoc]
      exact g.app z

private theorem atMark (hf : Retains f) (ih : Prior f b (nodes t))
    (p : Mark f b x y) (r : Red x t) (m : t ∈ pool b) : Fits b (nodes t) y := by
  obtain ⟨_,h,_,_,rfl,rfl,q⟩ := p
  obtain ⟨_,ps,g,l⟩ := hf r m
  exact (collect ih q ps g l h).up (by omega)

private theorem atEnd (ih : Prior f b (nodes t)) (p : Pair f b x y)
    (s : Spine Red x t) (m : t ∈ pool b) : Fits b (nodes t) y := by
  cases p with
  | tag l => exact (Fits.one l).up (positive t)
  | app l r =>
    cases s with
    | @app _ u _ v a c =>
      simp only [nodes] at ih ⊢
      have z := ih (by omega : nodes u < _) l (fromSpine a) (children m).1
      have d := ih (by omega : nodes v < _) r c (children m).2
      exact (z.app d).up (Nat.le_succ _)
  | _ => cases s; exact Fits.one m

private theorem along (hf : Retains f) (ih : Prior f b (nodes t)) (p : Pair f b x y)
    (r : Heads x u) (s : Spine Red u t) (m : t ∈ pool b) : Fits b (nodes t) y := by
  induction r generalizing y with
  | refl => exact atEnd ih p s m
  | cons e r rec =>
    rcases p.head e with h | ⟨_,a,d⟩
    · have g := (r.map id fromHead).trans (fromSpine s)
      exact atMark hf ih h (.cons (fromHead e) g) m
    · exact Fits.before (.single a) (rec d s)

/-- At most 2·leaves(t)−1 pieces suffice. No bound on the length
of the path, on the number of marks or on the initial term is used. -/
theorem smallLift (hf : Retains f) (p : Pair f b x y)
    (r : Red x t) (m : t ∈ pool b) : Fits b (nodes t) y := by
  induction e : nodes t using Nat.strongRecOn generalizing x y t with
  | ind n ih =>
    subst n
    obtain ⟨_,g,h⟩ := Presentation.HeadBound.project r
    exact along hf (fun l q s a => ih _ l q s a rfl) p g h m

end ParallelInput
