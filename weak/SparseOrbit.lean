import SparseReset

/-! On a homogeneous stretch it suffices that the class of a later
    prefix belongs to a finite pool. We use no literal return period. -/
namespace Interval.Sparse
open WeakCL T RankProof
variable {r x y a : T} {c m b n : Nat}

theorem orbit_conv (r : T) (e : Conv x y) (n : Nat) :
    Conv (orbit r x n) (orbit r y n) := by
  induction n with
  | zero => exact e
  | succ _ ih => exact ih.app (.refl _)

private theorem initial (r x : T) (n : Nat) :
    ∃ b, ∀ i ≤ n, Rep b (orbit r x i) := by
  obtain ⟨b,h⟩ := Whole.uniform (List.range (n+1))
    (fun i b => orbit r x i ∈ pool b) (fun _ _ _ l h => pool_mono l h)
    (fun _ => covered _)
  exact ⟨b,fun i hi => Represented.mem (h i (List.mem_range.mpr (Nat.lt_succ_of_le hi)))⟩

/-- One repeated class bounds the whole orbit, including the transient part. -/
theorem cycle {i j} (lt : i < j) (e : Conv (orbit r x i) (orbit r x j)) :
    ∃ b, ∀ n, Rep b (orbit r x n) := by
  obtain ⟨b,h⟩ := initial r x j
  refine ⟨b,?_⟩
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases low : n ≤ j
    · exact h n low
    · have eq : n = j + (n-j) := by omega
      have next := ih (i+(n-j)) (by omega)
      have same := orbit_conv r e (n-j)
      rw [← orbit_add, ← orbit_add, ← eq] at same
      exact Represented.conv next same.symm

private theorem oneExit (r x y : T) :
    ∃ m, ∀ i j, i ≤ j → Conv (orbit r x j) y → Rep m (orbit r x i) := by
  by_cases dup : ∃ i j, i < j ∧ Conv (orbit r x i) (orbit r x j)
  · obtain ⟨i,j,l,e⟩ := dup
    obtain ⟨b,h⟩ := cycle l e
    exact ⟨b,fun i _ _ _ => h i⟩
  by_cases hit : ∃ j, Conv (orbit r x j) y
  · obtain ⟨k,g⟩ := hit
    obtain ⟨m,h⟩ := initial r x k
    refine ⟨m,?_⟩
    intro i j l e
    by_cases le : j ≤ k
    · exact h _ (Nat.le_trans l le)
    exact (dup ⟨k,j,by omega,g.trans e.symm⟩).elim
  exact ⟨0,fun _ j _ h => (hit ⟨j,h⟩).elim⟩

/-- Uniform bound on prefixes up to any future visit to the pool c. -/
def Stays (r : T) (c m : Nat) (x : T) :=
  ∀ i j, i ≤ j → Rep c (orbit r x j) → Rep m (orbit r x i)

theorem Stays.up (h : Stays r c m x) (l : m ≤ n) : Stays r c n x :=
  fun i j e d => Interval.up (h i j e d) l

theorem Stays.conv (h : Stays r c m x) (e : Conv y x) : Stays r c m y :=
  fun i j l p => Represented.conv
    (h i j l (Represented.conv p (orbit_conv r e.symm _))) (orbit_conv r e _)

/-- One step spends no new budget, even with a convertible argument. -/
theorem Stays.next (h : Stays r c m x) (e : Conv a r) : Stays r c m (x ⬝ a) := by
  suffices Stays r c m (x ⬝ r) from this.conv ((Conv.refl _).app e)
  intro i j l p
  have g := h (1+i) (1+j) (Nat.add_le_add_left l 1)
  rw [orbit_add,orbit_add] at g
  exact g p

theorem uniformOrbit (r : T) (b c : Nat) :
    ∃ m, ∀ x, Rep b x → Stays r c m x := by
  obtain ⟨m,f⟩ := Whole.uniform (pool b) (fun x n => Stays r c n x)
    (fun _ _ _ l p => p.up l) fun x => by
      obtain ⟨n,h⟩ := Whole.uniform (pool c)
        (fun y n => ∀ i j, i ≤ j → Conv (orbit r x j) y → Rep n (orbit r x i))
        (fun _ _ _ l h i j a g => up (h i j a g) l) (oneExit r x)
      refine ⟨n,?_⟩
      rintro i j a ⟨y,d,g⟩
      exact h y d i j a g
  refine ⟨m,?_⟩
  rintro x ⟨u,d,g⟩
  exact (f u d).conv g

end Interval.Sparse
