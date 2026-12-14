import DirectedPath

/-! The stored calculation can change base. Rebuild its source estimate
from conversion classes of the successive prefixes without a length cost. -/
namespace Directed

structure Algebra (α : Type) where
  app : α → α → α
  cmp : Nat → α → α → Prop
  eqv : α → α → Prop
  grow : ∀ {b c x y}, b ≤ c → cmp b x y → cmp c x y
  trans : ∀ {b x y z}, cmp b x y → cmp b y z → cmp b x z
  apply : ∀ {b x y u v}, cmp b x y → cmp b u v → cmp b (app x u) (app y v)
  sound : ∀ {b x y}, cmp b x y → eqv x y
  common : ∀ {x y z}, eqv x z → eqv y z → eqv x y
  eventually : ∀ {x y}, eqv x y → ∃ b, cmp b x y

namespace Algebra
variable {α : Type} (A : Algebra α)

/-- The base and operands have small ancestors in U. Each accumulated
application, including the base, has a class representative in V. -/
def From (p : Nat) (U : List α) (x : α) := ∃ u ∈ U, A.cmp p u x
def ClassIn (V : List α) (x : α) := ∃ v ∈ V, A.eqv v x

inductive Built (p : Nat) (U V : List α) : α → Prop where
  | start {x} : A.From p U x → A.ClassIn V x → Built p U V x
  | next {x u} : Built p U V x → A.From p U u → A.ClassIn V (A.app x u) →
      Built p U V (A.app x u)

theorem table (D V : List α) :
    ∃ b, ∀ v ∈ V, ∀ u ∈ D, A.eqv v u → A.cmp b v u := by
  apply Estimate.finiteMax V
  · exact fun _ _ _ le h _ hu g => A.grow le (h _ hu g)
  intro v
  apply Estimate.finiteMax D
  · exact fun _ _ _ le h g => A.grow le (h g)
  intro u
  by_cases h : A.eqv v u
  · obtain ⟨b,k⟩ := A.eventually h
    exact ⟨b,fun _ => k⟩
  exact ⟨0,fun g => (h g).elim⟩

theorem prefixes (p : Nat) (U V : List α) :
    ∃ b, ∀ x, A.Built p U V x → A.From b V x := by
  let D := U ++ V.flatMap (fun v => U.map (A.app v))
  obtain ⟨k,t⟩ := A.table D V
  let b := max p k
  have lift (x y) (h : A.cmp p x y) : A.cmp b x y := A.grow (Nat.le_max_left ..) h
  have choose {x d} (hd : d ∈ D) (c : A.cmp b d x) (cl : A.ClassIn V x) :
      A.From b V x := by
    obtain ⟨v,hv,e⟩ := cl
    have r := t v hv d hd (A.common e (A.sound c))
    exact ⟨v,hv,A.trans (A.grow (Nat.le_max_right ..) r) c⟩
  refine ⟨b,?_⟩
  intro x h
  induction h with
  | start j m =>
    obtain ⟨u,f,l⟩ := j
    exact choose (List.mem_append_left _ f) (lift _ _ l) m
  | next _ j m ih =>
    obtain ⟨v,d,l⟩ := ih
    obtain ⟨u,f,r⟩ := j
    exact choose (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨v,d,List.mem_map.mpr ⟨u,f,rfl⟩⟩))
      (A.apply l (lift _ _ r)) m

end Algebra

namespace Controls
/-- A one-element class pool with arbitrarily many distinct prefixes.
At zero only increases are permitted. The base 1 cannot be recovered
from the representative 2 at zero budget. -/
def numbers : Algebra Nat where
  app x y := x + y
  cmp b x y := x ≤ y ∨ 0 < b
  eqv _ _ := True
  grow := by intros; omega
  trans := by intros; omega
  apply := by intros; omega
  sound := fun _ => trivial
  common := fun _ _ => trivial
  eventually := fun _ => ⟨1,Or.inr (by decide)⟩

theorem allLengths (n : Nat) : numbers.Built 0 [1] [2] (n+1) := by
  have one : numbers.From 0 [1] 1 :=
    ⟨1,by simp,Or.inl (Nat.le_refl _)⟩
  induction n with
  | zero => exact .start one ⟨2,by simp,trivial⟩
  | succ n ih =>
    exact Algebra.Built.next (x := n+1) (u := 1) ih one ⟨2,by simp,trivial⟩

theorem commonBudget :
    (∃ b, ∀ n : Nat, numbers.From b [2] (n+1)) ∧ ¬ numbers.From 0 [2] 1 := by
  obtain ⟨b,h⟩ := numbers.prefixes 0 [1] [2]
  exact ⟨⟨b,fun n => h _ (allLengths n)⟩,by simp [Algebra.From,numbers]⟩

end Controls
end Directed
