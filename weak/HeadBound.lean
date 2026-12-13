import Closing

/-! Project a literal reduct onto a finite head path. Only the terms
    at prefixes of the chosen hole address have to normalize at the head. -/
namespace Presentation
open WeakCL T

namespace HeadBound
variable {b n : Nat} {x y z : T}

private theorem carry (m : RankProof.Move b x y) (p : Heads y z) :
    ∃ u, Heads x u ∧ RankProof.Sync b u z := by
  induction p generalizing x with
  | refl =>
    obtain ⟨u,r,s⟩ := RankProof.expose m
    exact ⟨u,r.map id (fun e => e.head),s⟩
  | cons e _ ih =>
    obtain ⟨_,r,s⟩ := RankProof.expose m
    obtain ⟨_,g,d⟩ := s.flip.head e (fun _ _ _ _ a c => .app a c)
    obtain ⟨_,h,l⟩ := ih d
    exact ⟨_,(r.map id (fun e => e.head)).trans (.cons g h),l⟩

private theorem compose (d : RankProof.Sync b x y) (r : Spine Red y z) : Spine Red x z := by
  induction d generalizing z with
  | app _ g ih =>
    cases r with
    | app e f => exact .app (ih e) (g.red.trans f)
  | _ => cases r <;> constructor

theorem project (p : Red x y) : ∃ u, Heads x u ∧ Spine Red u y := by
  obtain ⟨_,m⟩ := RankProof.budget p
  clear p
  induction m with
  | refl =>
    exact ⟨_,.refl,by
      rename_i t
      induction t with
      | app _ _ ih _ => exact .app ih .refl
      | _ => constructor⟩
  | cons e _ ih =>
    obtain ⟨_,r,s⟩ := ih
    obtain ⟨_,a,d⟩ := carry e r
    exact ⟨_,a,compose d s⟩

def Ends (x : T) := ∃ z, Red x z ∧ ¬ ∃ v, Head z v

private theorem along (q : T → Nat → Prop) (small : ∀ t, Bdd (q t))
    (r : Heads x z) (stop : ¬ ∃ v, Head z v) :
    Bdd fun i => ∃ u, Heads x u ∧ q u i := by
  induction r with
  | @refl t =>
    obtain ⟨k,h⟩ := small t
    refine ⟨k,?_⟩
    rintro i ⟨_,g,p⟩
    cases g with
    | refl => exact h _ p
    | cons e _ => exact (stop ⟨_,e⟩).elim
  | @cons t a _ e _ ih =>
    obtain ⟨k,h⟩ := small t
    obtain ⟨l,f⟩ := ih stop
    refine ⟨max k l,?_⟩
    rintro i ⟨u,g,p⟩
    cases g with
    | refl => exact Nat.lt_of_lt_of_le (h _ p) (Nat.le_max_left ..)
    | cons e' r =>
      cases Head.det e e'
      exact Nat.lt_of_lt_of_le (f _ ⟨u,r,p⟩) (Nat.le_max_right ..)

/-- A bound at each possible head state suffices. If no index is
    reachable the starting term need not head-normalize. -/
theorem fromSpine (f : Nat → T) (ends : ∀ i, Ends (f i))
    (small : ∀ t, Bdd fun i => Spine Red t (f i)) (x : T) :
    Bdd fun i => Red x (f i) := by
  by_cases e : ∃ i, Red x (f i)
  · obtain ⟨i,r⟩ := e
    obtain ⟨_,p,s⟩ := ends i
    obtain ⟨u,g,h⟩ := project (r.trans p)
    have stop : ¬ ∃ v, Head u v := by
      rintro ⟨_,a⟩
      obtain ⟨_,d,_⟩ := h.head a (fun _ _ _ _ l m => l.app m)
      exact s ⟨_,d⟩
    obtain ⟨k,b⟩ := along (fun t j => Spine Red t (f j)) small g stop
    exact ⟨k,fun j m => b j (project m)⟩
  · exact ⟨0,fun i r => (e ⟨i,r⟩).elim⟩

def width : T → Nat
  | .app t _ => width t + 1
  | _ => 0

private theorem sameWidth (h : Spine Red x y) : width x = width y := by
  induction h with
  | app _ _ ih => exact congrArg Nat.succ ih
  | _ => rfl

private theorem under (h : Spine Red x y) : Red x y := by
  induction h with
  | app _ p ih => exact ih.app p
  | _ => exact .refl

def comb (j : Fin n) : Nat → Term n
  | 0 => .sym j
  | i+1 => comb j i ◇ .sym j

theorem closed (j : Fin n) (i : Nat) : (comb j i).Closed := by
  induction i with
  | zero => trivial
  | succ _ ih => exact ⟨ih,trivial⟩

theorem long (R : Rules n) (j : Fin n) (i : Nat) : i ≤ width (translate R (comb j i)) := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ _ ih => exact Nat.succ_le_succ ih

theorem finite (R : Rules n) (all : ∀ t : Term n, t.Closed → Ends (translate R t)) (j : Fin n)
    (p : Pattern n) (u : p.uses) (c : ∀ i, (p.fill (comb j i)).Closed) (x : T) :
    Bdd fun i => Red x (translate R (p.fill (comb j i))) := by
  induction p generalizing x with
  | fixed => cases u
  | hole =>
    apply fromSpine _ (fun i => all _ (c i)) _ x
    intro t
    refine ⟨width t + 1,fun i g => ?_⟩
    rw [sameWidth g]
    exact Nat.lt_succ_of_le (long R j i)
  | app a b l r =>
    apply fromSpine _ (fun i => all _ (c i)) _ x
    intro t
    cases t with
    | app f v =>
      rcases u with h|h
      · obtain ⟨k,s⟩ := l h (fun i => (c i).1) f
        refine ⟨k,fun i g => ?_⟩
        cases g with
        | app d _ => exact s i (under d)
      · obtain ⟨k,s⟩ := r h (fun i => (c i).2) v
        refine ⟨k,fun i g => ?_⟩
        cases g with
        | app _ d => exact s i d
    | _ => exact ⟨0,fun _ g => by cases g⟩

end HeadBound

theorem divergentOfUniform {n : Nat} {R : Rules n} (j : Fin n) (h : Uniform R) :
    ∃ t : Term n, t.Closed ∧ ¬ HeadBound.Ends (translate R t) := by
  apply Classical.byContradiction
  intro bad
  have all (t : Term n) (c : t.Closed) : HeadBound.Ends (translate R t) :=
    Classical.byContradiction fun f => bad ⟨t,c,f⟩
  obtain ⟨x,p,u,g⟩ := closedUniform j h
  obtain ⟨k,b⟩ := HeadBound.finite R all j p u
    (fun i => (g _ (HeadBound.closed j i)).1) (translate R x)
  exact Nat.lt_irrefl k (b k (simulate (g _ (HeadBound.closed j k)).2))

end Presentation
