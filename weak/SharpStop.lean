import UnaryChoice

/-! A bound on the remaining deterministic head steps never increases
    under an arbitrary weak SKI reduction. -/
namespace Sharp
open WeakCL T RankProof
variable {x y : T} {b i j : Nat}

def Stop (n : Nat) (x : T) := Shield.Idle (run x n)

theorem tickStop (e : Head x y) (n : Nat) : run x (n+1) = run y n := by
  induction n with
  | zero => exact tick_eq e
  | succ _ ih => rw [run,ih,run]

theorem later (h : Stop i x) (le : i ≤ j) : Stop j x := by
  induction le with
  | refl => exact h
  | step _ ih =>
    unfold Stop at ih ⊢
    simpa only [run,tick,dite_eq_right ih] using ih

theorem stopMove (h : Stop i x) (e : Move b x y) : Stop i y := by
  obtain ⟨_,s⟩ := safe base b
  obtain ⟨p,sync,strict,_⟩ := alignAll s e 0
  have grows (k) : k ≤ p k := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (strict k))
  rintro ⟨_,step⟩
  obtain ⟨u,g,_⟩ := (sync i).flip.head step (fun _ _ _ _ a c => .app a c)
  exact later h (grows i) ⟨u,g⟩

theorem stopRed (h : Stop i x) (e : Red x y) : Stop i y := by
  obtain ⟨_,r⟩ := budget e
  clear e
  induction r with
  | refl => exact h
  | cons e _ ih => exact ih (stopMove h e)

theorem headEnds (r : Heads x y) (h : Shield.Idle y) : ∃ n, Stop n x := by
  induction r with
  | refl => exact ⟨0,h⟩
  | cons e _ ih =>
    obtain ⟨n,f⟩ := ih h
    exact ⟨n+1,by unfold Stop; rw [tickStop e]; exact f⟩

theorem stops (e : Red x y) (h : Shield.Idle y) : ∃ n, Stop n x := by
  obtain ⟨u,r,s⟩ := Presentation.HeadBound.project e
  apply headEnds r
  rintro ⟨_,q⟩
  obtain ⟨_,p,_⟩ := s.head q (fun _ _ _ _ l m => l.app m)
  exact h ⟨_,p⟩

end Sharp
