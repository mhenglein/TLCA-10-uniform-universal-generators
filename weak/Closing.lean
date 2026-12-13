import Signatures

/-! The compiler introduces no free SKI variables. In an inhabited
    presentation we may also close a uniform diagram before simulating it. -/

namespace Presentation
open WeakCL T

variable {n m : Nat} {α β : Type}

private def pureExpr : Expr α → Prop
  | .lit t => T.Closed true t
  | .slot _ => True
  | .app p q => pureExpr p ∧ pureExpr q

private theorem pureBind (e : Expr (Fin (m+1) ⊕ α)) (p : pureExpr e) :
    pureExpr (bindOne e) := by
  induction e with
  | lit => exact ⟨trivial,p⟩
  | slot x =>
    cases x with
    | inr => exact ⟨trivial,trivial⟩
    | inl i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ => exact ⟨trivial,trivial⟩
  | app _ _ f g => exact ⟨⟨trivial,f p.1⟩,g p.2⟩

private theorem pureVec (e : Expr (Fin m ⊕ α)) (p : pureExpr e) :
    pureExpr (abstractVec m e) := by
  induction m with
  | succ m ih => exact ih _ (pureBind _ p)
  | zero =>
    change pureExpr (clearFin e)
    induction e with
    | lit => exact p
    | slot x => cases x with | inr => trivial | inl i => exact Fin.elim0 i
    | app _ _ f g => exact ⟨f p.1,g p.2⟩

private theorem allClosed (P : α → Prop) (op : α → α → α) (h : ∀ x y, P x → P y → P (op x y))
    (f : α) (g : Fin m → α) (p : P f) (q : ∀ i, P (g i)) : P (applyAll op f g) := by
  induction m with
  | zero => exact p
  | succ m ih => exact h _ _ (ih (fun j => g j.succ) (fun j => q j.succ)) (q 0)

private theorem pureTemplate (t : Tree n (Fin m)) : pureExpr (template t) := by
  induction t with
  | sym j =>
    unfold template
    exact allClosed pureExpr Expr.app (fun _ _ a b => ⟨a,b⟩) _ _ trivial (fun _ => trivial)
  | param => trivial
  | app _ _ f g => exact ⟨f,g⟩

private theorem pureProtect (i : Nat) (t : Expr α) (p : pureExpr t) :
    pureExpr (protectExpr i t) := by
  unfold protectExpr
  split
  · simp [pureExpr,T.Closed,p]
  · exact p

private theorem evalClosed (t : Expr Empty) (p : pureExpr t) : T.Closed true (eval Empty.elim t) := by
  induction t with
  | lit => exact p
  | slot i => exact Empty.elim i
  | app _ _ f g => exact ⟨f p.1,g p.2⟩

theorem imageClosed (R : Rules n) (j : Fin n) : T.Closed true (image R j) := by
  have bodyClosed (i : Fin n) : T.Closed true (code R i) :=
    evalClosed _ (pureVec _ (pureProtect _ _ (pureVec _ (pureTemplate _))))
  exact allClosed (T.Closed true) T.app (fun _ _ a b => ⟨a,b⟩) _ _ (bodyClosed j) bodyClosed

private def close (j : Fin n) (t : Term n) := subst (fun _ => .sym j) t

private theorem appCongr {x y a b : Term n} (p : x = y) (q : a = b) : x ◇ a = y ◇ b := by
  cases p
  cases q
  rfl

private theorem closeSubst (j : Fin n) (xs : α → Term n) (t : Tree n α) :
    close j (subst xs t) = subst (fun i => close j (xs i)) t := by
  induction t with
  | sym | param => rfl
  | app _ _ f g => exact appCongr f g

private theorem closeStep {R : Rules n} {x y : Term n} (j : Fin n) (e : Step R x y) :
    Step R (close j x) (close j y) := by
  induction e with
  | fire k xs =>
    rw [mapAll (close j) Tree.app Tree.app (fun _ _ => rfl),closeSubst]
    exact .fire k _
  | left _ f => exact .left f
  | right _ f => exact .right f

private def closePattern (j : Fin n) : Pattern n → Pattern n
  | .hole => .hole
  | .fixed t => .fixed (close j t)
  | .app p q => .app (closePattern j p) (closePattern j q)

private theorem fillClose (j : Fin n) (p : Pattern n) {t : Term n} (c : t.Closed) :
    close j (p.fill t) = (closePattern j p).fill t := by
  induction p with
  | fixed => rfl
  | hole =>
    change close j t = t
    induction t with
    | sym => rfl
    | param => cases c
    | app _ _ f g => exact appCongr (f c.1) (g c.2)
  | app _ _ f g => exact appCongr f g

theorem closedUniform {R : Rules n} (j : Fin n) (h : Uniform R) :
    ∃ (x : Term n) (p : Pattern n), p.uses ∧
      ∀ t, t.Closed → (p.fill t).Closed ∧ Path R x (p.fill t) := by
  obtain ⟨x,p,u,g⟩ := h
  have uses : (closePattern j p).uses ↔ p.uses := by
    clear u g
    induction p <;> simp_all [closePattern,Pattern.uses]
  refine ⟨close j x,closePattern j p,uses.mpr u, fun t c => ?_⟩
  rw [← fillClose j p c]
  have closed (a : Term n) : (close j a).Closed := by
    induction a with
    | sym | param => trivial
    | app _ _ f k => exact ⟨f,k⟩
  exact ⟨closed _,(g t c).map (close j) (closeStep j)⟩

end Presentation
