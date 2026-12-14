import ReadPath

/-! Independent of the names of the clear letters. The supply rule in
Fresh increases an arbitrary ceiling, so every newly supplied name can be
chosen distinct from every name seen earlier. -/
namespace Reading
open WeakCL T

inductive Fresh (i : Nat) : Nat → T → Prop where
  | hit {n x} : tip x = .var i → Fresh i n x
  | path {n x y} : Red x y → Fresh i n y → Fresh i n x
  | supply {n k x} : n < k → Fresh i k (x ⬝ .var k) → Fresh i n x
  | select {n x a} : Call x → tip x ≠ .var i → Operand a x → Fresh i n a → Fresh i n x

private inductive Same (i : Nat) : T → T → Prop where
  | k : Same i K K
  | s : Same i S S
  | id : Same i I I
  | name {a b} : (a = i ↔ b = i) → Same i (.var a) (.var b)
  | app {a b c d} : Same i a b → Same i c d → Same i (a ⬝ c) (b ⬝ d)

variable {i j n : Nat} {x y a b t u : T}

private theorem Same.self (i : Nat) (x : T) : Same i x x := by
  induction x with
  | var => exact .name .rfl
  | app _ _ l r => exact .app l r
  | K => exact .k
  | S => exact .s
  | I => exact .id

private theorem Same.step (g : Same i x y) (r : Step true x a) :
    ∃ b, Step true y b ∧ Same i a b := by
  induction r generalizing y with
  | left _ ih =>
    cases g with
    | app l p =>
      obtain ⟨_,e,h⟩ := ih l
      exact ⟨_,.left e,.app h p⟩
  | right _ ih =>
    cases g with
    | app l p =>
      obtain ⟨_,e,h⟩ := ih p
      exact ⟨_,.right e,.app l h⟩
  | i =>
    cases g with
    | app f a => cases f; exact ⟨_,.i rfl,a⟩
  | k =>
    cases g with
    | app f =>
      cases f with
      | app fn a => cases fn; exact ⟨_,.k,a⟩
  | s =>
    cases g with
    | app f c =>
      cases f with
      | app g b =>
        cases g with
        | app fn a => cases fn; exact ⟨_,.s,.app (.app a c) (.app b c)⟩

private theorem Same.red (g : Same i x y) (r : Red x a) :
    ∃ b, Red y b ∧ Same i a b := by
  induction r generalizing y with
  | refl => exact ⟨_,.refl,g⟩
  | cons e _ ih =>
    obtain ⟨_,s,t⟩ := g.step e
    obtain ⟨_,f,u⟩ := ih t
    exact ⟨_,.cons s f,u⟩

private theorem Same.operand (g : Same i x y) (p : Operand a x) :
    ∃ b, Operand b y ∧ Same i a b := by
  induction p generalizing y with
  | last => cases g with | app _ r => exact ⟨_,.last,r⟩
  | prev _ ih =>
    cases g with
    | app l =>
      obtain ⟨_,p,q⟩ := ih l
      exact ⟨_,.prev p,q⟩

private theorem Same.head (g : Same i x y) (e : tip x = .var j) :
    ∃ k, tip y = .var k ∧ (j = i ↔ k = i) := by
  induction g with
  | name a => cases e; exact ⟨_,rfl,a⟩
  | app _ _ ih _ => exact ih e
  | _ => cases e

private theorem changeNames (g : Same i x y) (h : i ≤ n) (r : Reads i x) : Fresh i n y := by
  induction r generalizing y n with
  | hit e =>
    obtain ⟨_,p,f⟩ := g.head e
    exact .hit (p.trans (congrArg T.var (f.mp rfl)))
  | path p _ ih =>
    obtain ⟨_,e,f⟩ := g.red p
    exact .path e (ih f h)
  | @supply x k ne _ ih =>
    have other : k = i ↔ n+1 = i := by omega
    exact .supply (Nat.lt_succ_self n) (ih (.app g (.name other)) (Nat.le.step h))
  | select a o _ ih =>
    obtain ⟨_,f⟩ := a
    obtain ⟨_,e,_⟩ := g.head f
    obtain ⟨_,p,f⟩ := g.operand o
    by_cases d : tip y = .var i
    · exact .hit d
    · exact .select ⟨_,e⟩ d p (ih f h)

theorem fresh_iff (h : i ≤ n) : Fresh i n x ↔ Reads i x := by
  refine ⟨fun p => ?_,changeNames (.self i x) h⟩
  induction p with
  | hit e => exact .hit e
  | path r _ ih => exact .path r (ih h)
  | supply e _ ih =>
    have f := Nat.lt_of_le_of_lt h e
    exact .supply (Ne.symm (Nat.ne_of_lt f)) (ih (Nat.le_of_lt f))
  | select c _ p _ ih => exact .select c p (ih h)

end Reading
