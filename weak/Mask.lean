import ReadPositions

/-! Compare two displays at one future position. The hidden variable calls
may have different heads, different operands and different arities. -/
namespace Reading
open WeakCL T

inductive Mask (i j : Nat) : T → T → Prop where
  | k : Mask i j K K
  | s : Mask i j S S
  | id : Mask i j I I
  | mark : Mask i j (.var i) (.var j)
  | box {x y} : Call x → Avoid i x → Call y → Avoid j y → Mask i j x y
  | app {x y a b} : Mask i j x y → Mask i j a b → Mask i j (x ⬝ a) (y ⬝ b)

namespace Mask
variable {x y z a b u t : T} {i j k l : Nat}

theorem symm (m : Mask i j x y) : Mask j i y x := by
  induction m with
  | k => exact .k
  | s => exact .s
  | id => exact .id
  | mark => exact .mark
  | box p q r s => exact .box r s p q
  | app _ _ p q => exact .app p q

theorem name (e : k = i ↔ l = j) : Mask i j (.var k) (.var l) := by
  by_cases h : k = i
  · obtain rfl := e.mp h
    subst k
    exact .mark
  · exact .box ⟨_,rfl⟩ h ⟨_,rfl⟩ (fun q => h (e.mpr q))

theorem head (m : Mask i j x y) (e : tip x = .var i) : tip y = .var j := by
  induction m with
  | mark => rfl
  | app _ _ ih _ => exact ih e
  | box _ h => exact (h.tip_ne e).elim
  | _ => cases e

theorem call (m : Mask i j x y) (p : Call x) : Call y := by
  induction m with
  | mark => exact ⟨_,rfl⟩
  | box _ _ q => exact q
  | app _ _ ih _ => exact ih p
  | _ => obtain ⟨_,e⟩ := p; cases e

private theorem separate (m : Mask i j (x ⬝ a) y) (p : ¬ Call x) :
    ∃ f b, y = f ⬝ b ∧ Mask i j x f ∧ Mask i j a b := by
  cases m with
  | app l r => exact ⟨_,_,rfl,l,r⟩
  | box q => exact (p q).elim

private theorem ncK : ¬ Call K := by rintro ⟨_,e⟩; cases e
private theorem ncS : ¬ Call S := by rintro ⟨_,e⟩; cases e
private theorem ncI : ¬ Call I := by rintro ⟨_,e⟩; cases e

theorem step (m : Mask i j x y) (r : Step true x z) :
    ∃ t, Red y t ∧ Mask i j z t := by
  induction m generalizing z with
  | box p h q g => exact ⟨_,.refl,.box (p.red (.single r)) (h.step r) q g⟩
  | app l h ih jh =>
    cases r with
    | left e =>
      obtain ⟨_,d,g⟩ := ih e
      exact ⟨_,d.left _,.app g h⟩
    | right e =>
      obtain ⟨_,d,g⟩ := jh e
      exact ⟨_,d.right _,.app l g⟩
    | i =>
      cases l with
      | id => exact ⟨_,.single (.i rfl),h⟩
      | box p => exact (ncI p).elim
    | k =>
      obtain ⟨_,_,rfl,g,p⟩ := l.separate ncK
      cases g with
      | k => exact ⟨_,.single .k,p⟩
      | box q => exact (ncK q).elim
    | s =>
      obtain ⟨_,_,rfl,g,q⟩ := l.separate ncS
      obtain ⟨_,_,rfl,e,p⟩ := g.separate ncS
      cases e with
      | s => exact ⟨_,.single .s,.app (.app p h) (.app q h)⟩
      | box w => exact (ncS w).elim
  | _ => cases r

theorem red (m : Mask i j x y) (r : Red x z) :
    ∃ t, Red y t ∧ Mask i j z t := by
  induction r generalizing y with
  | refl => exact ⟨_,.refl,m⟩
  | cons e _ ih =>
    obtain ⟨_,d,n⟩ := m.step e
    obtain ⟨_,f,p⟩ := ih n
    exact ⟨_,d.trans f,p⟩

/-- An internal operand of a box cannot lead to the observed name.
All other operands agree, measured from the outside of the spine. -/
theorem operand (m : Mask i j x y) (e : Operand a x) (p : Reads i a) :
    ∃ b, Operand b y ∧ Mask i j a b := by
  induction e generalizing y with
  | last =>
    cases m with
    | app _ r => exact ⟨_,.last,r⟩
    | box _ h => exact (h.2.unread p).elim
  | prev e ih =>
    cases m with
    | app l =>
      obtain ⟨_,q,o⟩ := ih l
      exact ⟨_,.prev q,o⟩
    | box _ h => exact ((h.1.operand e).unread p).elim

theorem reads (m : Mask i j x y) (p : Reads i x) : Reads j y := by
  induction p generalizing y with
  | hit e => exact .hit (m.head e)
  | path r _ ih =>
    obtain ⟨_,d,q⟩ := m.red r
    exact .path d (ih q)
  | supply _ _ ih =>
    exact .supply (Nat.succ_ne_self j)
      (ih (.app m (.box ⟨_,rfl⟩ (by assumption) ⟨_,rfl⟩ (Nat.succ_ne_self j))))
  | select q a p ih =>
    obtain ⟨_,d,l⟩ := m.operand a p
    exact .select (m.call q) d (ih l)

theorem visible (m : Mask i j x y) (v : Visible i x) : Visible j y := by
  induction v generalizing y with
  | here p q => exact .here (m.call p) (m.reads q)
  | left nc _ ih =>
    obtain ⟨_,_,rfl,l,r⟩ := m.separate nc
    exact .left (fun p => nc (m.symm.call p)) (ih l)
  | right nc _ ih =>
    obtain ⟨_,_,rfl,l,r⟩ := m.separate nc
    exact .right (fun p => nc (m.symm.call p)) (ih r)

theorem hidden (m : Mask i j x y) (e : Hidden i x) : Hidden j y := by
  obtain ⟨_,d,h⟩ := e
  obtain ⟨_,r,n⟩ := m.red d
  exact ⟨_,r,covered_iff.mpr (fun v => covered_iff.mp h (n.symm.visible v))⟩

end Mask
end Reading
