import DirectedPath

namespace Directed.Controls
open Trace

/-- Arbitrarily many low insertions between two measurements. -/
def delayed (k : Nat) : Word := fun n => n + 1 - k

theorem insert (k : Nat) : Match 0 (delayed 0) (delayed k) (fun n => n+k) := by
  unfold delayed
  refine ⟨by intros; omega,by intros; omega,?_⟩
  intro j e
  exact ⟨j-k,by omega,by omega⟩

theorem remove (k : Nat) : Match 0 (delayed k) (delayed 0) (fun n => n-k) := by
  unfold delayed
  refine ⟨by intros; omega,by intros; omega,?_⟩
  intro j e
  exact ⟨j+k,by omega,by omega⟩

theorem linkOfMatch {x y : Word} {f} (h : Match 0 y x f) : Link 0 x y f :=
  ⟨fun _ e => Nat.le_of_eq (h.eq _ e).symm,h.order,0,h⟩

/-- The estimate is inhabited by all delays, even with no middle
bound on the index of the first nonzero event. -/
def shifts : Estimate (fun _ _ : Nat => True) 0 where
  word := delayed
  cost k a := delayed k (a+k)
  value k := delayed k k
  below := by unfold delayed; intros; omega
  limit := 0
  edge := by
    intro x y _
    exact ⟨_,linkOfMatch ((remove y).comp (insert x)),by unfold delayed; intros; omega⟩

theorem middle :
    ∃ b, ∀ k, delayed k k ≤ b ∧ (∀ i, i < k → delayed k i = 0) := by
  obtain ⟨b,h⟩ := shifts.uniform [0]
  refine ⟨b,fun k => ⟨?_,by unfold delayed; intros; omega⟩⟩
  exact h 0 (by simp) 0 (by simp) k (.step trivial (.stop _)) (.step trivial (.stop _))

/-- At a bounded first word a link can genuinely lose positions. -/
theorem loss :
    Link 0 (fun _ => 1) (fun _ => 0) id ∧
    ¬ ∃ f, Match 0 (fun _ => 0) (fun _ => 1) f := by
  refine ⟨⟨by intros; omega,by intros; omega,1,
    by intros; omega,by intros; omega,by intros; omega⟩,?_⟩
  rintro ⟨_,m⟩
  obtain ⟨i,t,_⟩ := m.onto 0 (by decide)
  exact Nat.lt_irrefl _ t

/-- Without eventual exact matching a strict shift would satisfy
both inequalities on the same unbounded word. -/
theorem strictShift :
    (∀ i, delayed 0 i ≤ delayed 0 (i+1)) ∧
    (∀ i j : Nat, i < j → i+1 < j+1) ∧
    ¬ Link 0 (delayed 0) (delayed 0) Nat.succ := by
  refine ⟨by unfold delayed; intros; omega,by intros; omega,?_⟩
  rintro ⟨_,_,b,m⟩
  have e := m.eq b (by unfold delayed; omega)
  simp [delayed] at e

end Directed.Controls
