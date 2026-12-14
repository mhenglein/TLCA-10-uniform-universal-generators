import Directed

/-! A local maximum estimate along one matched edge extends uniformly
to every intermediate point with endpoints in a fixed finite pool. -/
namespace Directed
open Trace

variable {α : Type} {E : α → α → Prop} {x y z : α}

inductive Walk (E : α → α → Prop) : α → α → Prop where
  | stop (x : α) : Walk E x x
  | step {x y z : α} : E x y → Walk E y z → Walk E x z

theorem Walk.trans (h : Walk E x y) (k : Walk E y z) : Walk E x z := by
  induction h with
  | stop => exact k
  | step s _ ih => exact .step s (ih k)

/-- cost x a includes the desired measurement on x and may include
the measurements of all head states through the first label above a. -/
structure Estimate (E : α → α → Prop) (p : Nat) where
  word : α → Word
  cost : α → Nat → Nat
  value : α → Nat
  below : ∀ x a, value x ≤ cost x a
  limit : Nat
  edge : ∀ {x y}, E x y → ∃ f, Link p (word x) (word y) f ∧
    ∀ a, p ≤ a → Match a (word y) (word x) f → cost y a ≤ max (cost x a) limit

namespace Estimate
variable {p : Nat} (s : Estimate E p)

theorem chain (h : Walk E x y) :
    ∃ f, Link p (s.word x) (s.word y) f ∧
    ∀ a, p ≤ a → Match a (s.word y) (s.word x) f →
      s.cost y a ≤ max (s.cost x a) s.limit := by
  induction h with
  | stop x => exact ⟨id,.refl _ _,fun _ _ _ => Nat.le_max_left ..⟩
  | step e _ ih =>
    obtain ⟨f,l,u⟩ := s.edge e
    obtain ⟨g,m,v⟩ := ih
    refine ⟨_,l.comp m,?_⟩
    intro a pa all
    obtain ⟨i,j⟩ := l.split m pa all
    have r := u _ pa i
    have t := v _ pa j
    omega

/-- For a bounded first word take the empty high subword. Otherwise
use a reference from the same starting point to the same endpoint. -/
theorem cutoff (x z : α) :
    ∃ a, p ≤ a ∧ ∀ f, Link p (s.word x) (s.word z) f →
      Match a (s.word z) (s.word x) f := by
  by_cases unb : ∀ n, ∃ i, n < s.word x i
  · by_cases ex : ∃ f, Link p (s.word x) (s.word z) f
    · obtain ⟨_,l⟩ := ex
      obtain ⟨b,t⟩ := l.high
      obtain ⟨_,ref⟩ := t.reverse
      exact ⟨max p b,Nat.le_max_left ..,fun _ m =>
        m.exactAt (Nat.le_max_left ..) (ref.up (Nat.le_max_right ..)) unb⟩
    · exact ⟨p,Nat.le_refl _,fun f h => (ex ⟨f,h⟩).elim⟩
  · obtain ⟨n,h⟩ := Classical.not_forall.mp unb
    have small : ∀ i, s.word x i ≤ n := fun i =>
      Nat.le_of_not_gt fun t => h ⟨i,t⟩
    refine ⟨max p n,Nat.le_max_left ..,?_⟩
    intro f l
    have low (i) : s.word z i ≤ max p n := by
      by_cases g : p < s.word z i
      · exact Nat.le_trans (l.le i g) (Nat.le_trans (small _) (Nat.le_max_right ..))
      · omega
    exact ⟨fun i e => (Nat.not_lt_of_ge (low i) e).elim,
      fun i j e => (Nat.not_lt_of_ge (low i) e).elim,
      fun i e => (Nat.not_lt_of_ge (Nat.le_trans (small i) (Nat.le_max_right ..)) e).elim⟩

theorem pair (x z : α) :
    ∃ b, ∀ y, Walk E x y → Walk E y z → s.value y ≤ b := by
  obtain ⟨a,pa,matchAll⟩ := s.cutoff x z
  refine ⟨max (s.cost x a) s.limit,?_⟩
  intro y u v
  obtain ⟨f,l,h⟩ := s.chain u
  obtain ⟨g,m,_⟩ := s.chain v
  have first := (l.split m pa (matchAll _ (l.comp m))).1
  exact Nat.le_trans (s.below _ _) (h a pa first)

theorem finiteMax (L : List α) (P : α → Nat → Prop)
    (mono : ∀ x i j, i ≤ j → P x i → P x j)
    (each : ∀ x, ∃ b, P x b) : ∃ b, ∀ x ∈ L, P x b := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨a,u⟩ := each x
    obtain ⟨b,v⟩ := ih
    exact ⟨max a b,List.forall_mem_cons.mpr
      ⟨mono _ _ _ (Nat.le_max_left ..) u,
        fun y h => mono y _ _ (Nat.le_max_right ..) (v y h)⟩⟩

theorem uniform (L : List α) :
    ∃ b, ∀ x ∈ L, ∀ z ∈ L, ∀ y, Walk E x y → Walk E y z → s.value y ≤ b := by
  apply finiteMax L
  · exact fun x i j h t z hz y l r => Nat.le_trans (t z hz y l r) h
  intro x
  exact finiteMax L _ (fun z i j h t y l r => Nat.le_trans (t y l r) h) (s.pair x)

end Estimate
end Directed
