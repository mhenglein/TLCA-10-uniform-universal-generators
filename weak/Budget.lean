import WeakCL.Occurrences
import Rigidity

/- A rank is presented by its finite set of positive tests at each term.
   Only the maximum matters to the numerical trace. -/
namespace RankProof
open WeakCL T

def pool : Nat → List T
  | 0 => [K,S,I]
  | n+1 => let l := pool n
           l ++ (.var n :: l.flatMap (fun a => l.map (app a)))

theorem pool_mono {a b : Nat} (h : a ≤ b) : pool a ⊆ pool b := by
  induction h with
  | refl => exact List.Subset.refl _
  | step _ ih => exact List.Subset.trans ih (List.subset_append_left ..)

theorem covered (t : T) : ∃ b, t ∈ pool b := by
  induction t with
  | K | S | I => exact ⟨0, by simp [pool]⟩
  | var i => exact ⟨i+1, by simp [pool]⟩
  | app p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨max a b + 1, ?_⟩
    apply List.mem_append_right
    apply List.mem_cons_of_mem
    exact List.mem_flatMap.mpr ⟨p, pool_mono (Nat.le_max_left ..) ha, List.mem_map.mpr
      ⟨q, pool_mono (Nat.le_max_right ..) hb, rfl⟩⟩

def Small (b : Nat) (t : T) := ∃ u ∈ pool b, Red u t
def Cheap (b : Nat) : Rule → Prop
  | .k p q => Small b p ∧ Small b q
  | .s p q r => Small b p ∧ Small b q ∧ Small b r
  | .i p => Small b p
abbrev Move (b : Nat) := Dev (Cheap b)
abbrev Route (b : Nat) := Star (Move b)

variable {a b i n k : Nat} {t u v : T}

theorem Small.mono (p : Small a t) (h : a ≤ b) : Small b t := by
  obtain ⟨w, m, r⟩ := p
  exact ⟨w, pool_mono h m, r⟩

theorem Small.red (p : Small a t) (h : Red t u) : Small a u := by
  obtain ⟨w, m, r⟩ := p
  exact ⟨w, m, r.trans h⟩

theorem hereditary (b : Nat) : Hereditary (Cheap b) := by
  intro r s p h
  cases h with
  | k x y => exact ⟨p.1.red x, p.2.red y⟩
  | s x y z => exact ⟨p.1.red x, p.2.1.red y, p.2.2.red z⟩
  | i x => exact Small.red p x

theorem increase (le : a ≤ b) : ∀ r, Cheap a r → Cheap b r := by
  intro r p
  cases r with
  | k => exact ⟨p.1.mono le, p.2.mono le⟩
  | s => exact ⟨p.1.mono le, p.2.1.mono le, p.2.2.mono le⟩
  | i => exact Small.mono p le

theorem raiseRoute (h : Route a t u) (le : a ≤ b) : Route b t u :=
  h.map id (fun d => d.mono (increase le))

theorem budget (r : Red t u) : ∃ b, Route b t u := by
  induction r with
  | refl => exact ⟨0, .refl⟩
  | @cons p q _ e rest ih =>
    obtain ⟨m, path⟩ := ih
    have single : ∃ n, Move n p q := by
      have sm (z : T) : ∃ n, Small n z := by
        obtain ⟨n, hn⟩ := covered z
        exact ⟨n,z,hn,.refl⟩
      clear path rest
      induction e with
      | @k a b =>
        obtain ⟨i,h⟩ := sm a
        obtain ⟨j,g⟩ := sm b
        exact ⟨max i j, .k ⟨h.mono (by omega), g.mono (by omega)⟩⟩
      | @s a b c =>
        obtain ⟨i,h⟩ := sm a
        obtain ⟨j,g⟩ := sm b
        obtain ⟨l,f⟩ := sm c
        exact ⟨max i (max j l), .s ⟨h.mono (by omega), g.mono (by omega), f.mono (by omega)⟩⟩
      | @i a _ => obtain ⟨n,h⟩ := sm a; exact ⟨n, .i h⟩
      | left _ ih => obtain ⟨n,h⟩ := ih; exact ⟨n,.app h .refl⟩
      | right _ ih => obtain ⟨n,h⟩ := ih; exact ⟨n,.app .refl h⟩
    obtain ⟨n,d⟩ := single
    exact ⟨max n m,.cons (d.mono (increase (Nat.le_max_left ..)))
      (raiseRoute path (Nat.le_max_right ..))⟩

structure Rank where
  test : Nat → T → Prop
  finite : ∀ t, Bdd (fun i => test i t)
  pull : ∀ i, Pull (test i)
  stable : ∀ b, ∃ L, ∀ i, L ≤ i → ∀ ⦃t u⦄, Move b t u → test i t → test i u

structure Safe (f : Rank) (b L : Nat) : Prop where
  keep : ∀ i, L ≤ i → ∀ ⦃t u⦄, Move b t u → f.test i t → f.test i u
  low : ∀ i, L ≤ i → ∀ ⦃t⦄, Small b t → ¬ f.test i t

theorem safe (f : Rank) (b : Nat) : ∃ L, Safe f b L := by
  obtain ⟨m,h⟩ := f.stable b
  obtain ⟨n,g⟩ := Bdd.list (l := pool b) (p := fun t i => f.test i t) fun t _ => f.finite t
  refine ⟨max m n, fun i le => h i (by omega), ?_⟩
  rintro i le t ⟨u,m,r⟩ p
  have := g i ⟨u,m,f.pull i r p⟩
  omega

end RankProof
