import Mask

/-! At later positions survival ignores the internal arities of all old
calls. The displays can be reached by unrelated reduction sequences. -/
namespace Reading
open WeakCL T

/-- Blanks may be old calls with arbitrary arguments. The calls below
the two cuts a,b must avoid all names still to be appended. -/
inductive Display (a b : Nat) : T → T → Prop where
  | k : Display a b K K
  | s : Display a b S S
  | id : Display a b I I
  | blank {x y} :
      Call x → (∀ i, a < i → Avoid i x) →
      Call y → (∀ j, b < j → Avoid j y) → Display a b x y
  | app {x y u v} :
      Display a b x y → Display a b u v → Display a b (x ⬝ u) (y ⬝ v)

variable {p q x y u v : T} {a b i j n r s : Nat}

theorem Display.atName (d : Display a b x y) (h : a < i) (l : b < j) :
    Mask i j x y := by
  induction d with
  | k => exact .k
  | s => exact .s
  | id => exact .id
  | blank f g k m => exact .box f (g _ h) k (m _ l)
  | app _ _ e t => exact .app e t

theorem E_iff (l : 0 < i) (h : i ≤ n) :
    E p n i ↔ ¬ Hidden i (word p n) := by
  constructor
  · rintro e ⟨_,d,g⟩
    exact covered_iff.mp g (g_iff.mp (e _ d)).2.2
  · intro e t d
    refine g_iff.mpr ⟨l,h,?_⟩
    apply Classical.byContradiction
    intro f
    exact e ⟨_,d,covered_iff.mpr f⟩

theorem E.earlier (e : E p (n+1) i) (l : 0 < i) (h : i ≤ n) : E p n i := by
  apply (E_iff l h).mpr
  intro g
  have f : Hidden i (.var (n+1)) :=
    ⟨_,.refl,.ofAvoid (Nat.ne_of_gt (Nat.lt_succ_of_le h))⟩
  exact (E_iff l (Nat.le_succ_of_le h)).mp e (g.app f)

def Along (a : Nat) (x : T) : Nat → T
  | 0 => x
  | n+1 => Along a x n ⬝ .var (a+n+1)

theorem Display.along (d : Display a b x y) (s : Nat) (h : 0 < i) :
    Mask (a+i) (b+i) (Along a x s) (Along b y s) := by
  induction s with
  | zero => exact d.atName (by omega) (by omega)
  | succ _ ih => exact .app ih (.name (by omega))

theorem Hidden.before (r : Red x y) (h : Hidden i y) : Hidden i x := by
  obtain ⟨_,d,g⟩ := h
  exact ⟨_,r.trans d,g⟩

theorem along_conv (e : Conv (word p a) x) (s : Nat) :
    Conv (word p (a+s)) (Along a x s) := by
  induction s with
  | zero => exact e
  | succ _ ih => exact ih.app (.refl _)

theorem Hidden.joined (e : Conv x y) (h : Hidden i x) : Hidden i y := by
  obtain ⟨_,l,r⟩ := e
  exact .before r (h.red l)

/-- Only the displays, not the programs or their histories, have to
agree. The equivalence concerns precisely the positions after each cut. -/
theorem shift (l : Conv (word p a) x) (r : Conv (word q b) y)
    (d : Display a b x y) (pos : 0 < i) (le : i ≤ s) :
    E p (a+s) (a+i) ↔ E q (b+s) (b+i) := by
  rw [E_iff (by omega) (by omega),E_iff (by omega) (by omega)]
  have m := d.along s pos
  exact not_congr ⟨fun h => .joined (along_conv r s).symm (m.hidden (h.joined (along_conv l s))),
    fun h => .joined (along_conv l s).symm (m.symm.hidden (h.joined (along_conv r s)))⟩

end Reading
