import RowFixed

/-! Localize the obstruction to inputs short enough to be visible in
    one specified pattern. No bound on the source is needed. -/
namespace Signal
open Presentation (Term Pattern)
open Presentation.Choice (holes)
variable {n : Nat} {p : Program n}

private theorem unboundedRow {K : Nat}
    (h : ∀ b, ¬ ∀ i ≤ K, Bounded p (initial p i) b) :
    ∃ i ≤ K, Productive p i := by
  have productive (i : Nat) (u : ∀ b, ¬ Bounded p (initial p i) b) : Productive p i := by
    intro b
    exact Classical.byContradiction fun z => u b fun k d r =>
      Nat.le_of_not_gt fun e => z ⟨k,d,e,r⟩
  induction K with
  | zero =>
    exact ⟨0,Nat.le_refl _,productive 0 fun b v => h b fun i e => by
      rw [Nat.eq_zero_of_le_zero e]; exact v⟩
  | succ K ih =>
    by_cases hi : ∃ b, Bounded p (initial p (K+1)) b
    · obtain ⟨b,hb⟩ := hi
      have rest : ∀ a, ¬ ∀ i ≤ K, Bounded p (initial p i) a := by
        intro a cap
        apply h (max a b)
        intro i le k d r
        by_cases e : i = K+1
        · subst i; exact Nat.le_trans (hb _ _ r) (Nat.le_max_right ..)
        · exact Nat.le_trans (cap i (by omega) _ _ r) (Nat.le_max_left ..)
      obtain ⟨i,le,u⟩ := ih rest
      exact ⟨i,by omega,u⟩
    · exact ⟨K+1,Nat.le_refl _,productive _ fun b v => hi ⟨b,v⟩⟩

theorem shortInput {x : Term (n+15)} {c : Pattern (n+15)} (hc : 0 < holes c)
    (gen : ∀ t, t.Closed → Presentation.Choice.Path (table p) x (c.fill t)) :
    ∃ i ≤ fixedLight c, Productive p i := by
  apply unboundedRow
  intro b cap
  let K := fixedLight c
  let B := marks (read x) + K * (b+K)
  have h := count c B
  have e := fromPath (gen (write (many n B)) (test n B).1)
  obtain ⟨j,le,g⟩ := Cost.path e (initialCost p _)
  have bound := g.bound cap (Nat.le_of_eq h.1)
  rw [h.1] at bound
  exact Nat.not_lt_of_le (Nat.le_trans bound (Nat.add_le_add_right le _)) (h.2 hc)

end Signal
