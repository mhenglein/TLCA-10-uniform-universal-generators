import Profiles
import ClockResult

/-!
Count only the successful indices. Equality of the resulting profiles
does not have to be tested. The certificate contains just indices and
ordinary paths, all ending at the same finite tree.
-/
namespace Observation
open WeakCL T Clock
variable {D t v : T} {i j : Nat}

def bound (v : T) := 2 ^ width v v

def Many (D t v : T) :=
  ∃ ns : List Nat, ns.Nodup ∧ bound v < ns.length ∧ ∀ n ∈ ns, Red (iter D t n) v

def Often (D t v : T) := ∀ m : Nat, ∃ n, m ≤ n ∧ Red (iter D t n) v

private def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

private theorem count (n) : (words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [words,List.length_append,List.length_map,ih,Nat.pow_succ,Nat.mul_two]

private theorem member (xs : List Bool) : xs ∈ words xs.length := by
  induction xs with
  | nil => exact List.mem_cons_self
  | cons b xs ih =>
    cases b
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨xs,ih,rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨xs,ih,rfl⟩)

private theorem separate {α : Type} (f : Nat → α) {ns : List Nat}
    (p : ns.Nodup) (inj : ∀ a ∈ ns, ∀ b ∈ ns, f a = f b → a = b) :
    (ns.map f).Nodup := by
  induction ns with
  | nil => exact .nil
  | cons a ns ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp p
    apply List.nodup_cons.mpr
    refine ⟨?_,ih tail (fun i hi j hj =>
      inj i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj))⟩
    intro e
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp e
    have r := inj b (List.mem_cons_of_mem _ hb) a List.mem_cons_self eq
    exact fresh (r ▸ hb)

theorem collision (p : Many D t v) :
    ∃ i j : Nat, i < j ∧ Red (iter D t i) v ∧ Red (iter D t j) v ∧
      profile v v (iter D t i) = profile v v (iter D t j) := by
  obtain ⟨ns,nd,large,hits⟩ := p
  let f := fun n => profile v v (iter D t n)
  apply Classical.byContradiction
  intro bad
  have dis : (ns.map f).Nodup := by
    apply separate f nd
    intro i hi j hj eq
    rcases Nat.lt_trichotomy i j with lt|same|gt
    · exact (bad ⟨i,j,lt,hits _ hi,hits _ hj,eq⟩).elim
    · exact same
    · exact (bad ⟨j,i,gt,hits _ hj,hits _ hi,eq.symm⟩).elim
  have sub : ns.map f ⊆ words (width v v) := by
    intro s h
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp h
    have size : (f n).length = width v v := profile_size v (hits n hn)
    rw [← size]
    exact member (f n)
  have small := dis.length_le_of_subset sub
  rw [count,List.length_map] at small
  exact (Nat.not_lt_of_ge small) large

theorem periodic (p : Many D t v) :
    ∃ i j : Nat, i < j ∧ Red (iter D t i) v ∧
      ∀ m, Red (iter D t (i+m)) v ↔ Red (iter D t (j+m)) v := by
  obtain ⟨i,j,lt,hi,hj,eq⟩ := collision p
  refine ⟨i,j,lt,hi,fun m => ?_⟩
  have lift {x y} (l : Le v x y) (n : Nat) :
      Le v (iter D x n) (iter D y n) := by
    induction n with
    | zero => exact l
    | succ n ih => exact (Le.refl ..).app ih
  have add (a m : Nat) : iter D t (a+m) = iter D (iter D t a) m := by
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg (D ⬝ ·) ih
  rw [add i,add j]
  exact ⟨lift (transfer hi hj eq) m .hole,lift (transfer hj hi eq.symm) m .hole⟩

theorem threshold (D t v : T) : Many D t v ↔ Often D t v := by
  constructor
  · intro h
    obtain ⟨i,j,lt,start,repeats⟩ := periodic h
    have more (m : Nat) : ∃ n, i + m ≤ n ∧ Red (iter D t n) v := by
      induction m with
      | zero => exact ⟨i,Nat.le_refl _,start⟩
      | succ m ih =>
        obtain ⟨n,le,r⟩ := ih
        refine ⟨j+(n-i),by omega,(repeats (n-i)).mp ?_⟩
        rwa [show i+(n-i) = n by omega]
    intro m
    obtain ⟨n,le,r⟩ := more m
    exact ⟨n,by omega,r⟩
  · intro h
    have choose (k m : Nat) : ∃ ns : List Nat, ns.Nodup ∧ ns.length = k ∧
        ∀ n ∈ ns, m ≤ n ∧ Red (iter D t n) v := by
      induction k generalizing m with
      | zero => exact ⟨[],.nil,rfl,by simp⟩
      | succ k ih =>
        obtain ⟨i,hi,r⟩ := h m
        obtain ⟨ns,nd,len,all⟩ := ih (i+1)
        have fresh : i ∉ ns := fun e => (Nat.not_succ_le_self i) (all i e).1
        refine ⟨i::ns,List.nodup_cons.mpr ⟨fresh,nd⟩,congrArg Nat.succ len,?_⟩
        intro n e
        rcases List.mem_cons.mp e with rfl|e
        · exact ⟨hi,r⟩
        · obtain ⟨g,u⟩ := all n e
          exact ⟨by omega,u⟩
    obtain ⟨ns,nd,len,all⟩ := choose (bound v + 1) 0
    exact ⟨ns,nd,by omega,fun n h => (all n h).2⟩

theorem finiteCertificate (D t : T) : Recurs D t ↔ ∃ v, Many D t v :=
  ⟨fun ⟨v,h⟩ => ⟨v,(threshold D t v).mpr h⟩,
   fun ⟨v,h⟩ => ⟨v,(threshold D t v).mp h⟩⟩

theorem three : Many I K K := by
  refine ⟨[0,1,2],by decide,by decide,?_⟩
  intro n memberProof
  clear memberProof
  induction n with
  | zero => exact .refl
  | succ _ ih => exact .cons (.i rfl) ih

theorem expanding : ¬ ∃ v, Many K seed v :=
  fun p => negative seed ((finiteCertificate K seed).mpr p)

/-- The designated exposure is I K. Reducing the inner argument
    first changes the root of the projected endpoint to K. -/
theorem delayed : Heads (I ⬝ (I ⬝ K)) (I ⬝ K) ∧
    Step true (I ⬝ (I ⬝ K)) (I ⬝ K) ∧ Heads (I ⬝ K) K ∧ Dev AnyRule (I ⬝ K) K :=
  ⟨.single .i,.right (.i rfl),.single .i,.i trivial⟩

end Observation
