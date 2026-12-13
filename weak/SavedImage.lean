import Register

/-! A blocked alternative may carry the entire competing call.
    The projection keeps a second derivation for it, even when a pending
    argument is copied and its copies subsequently evolve independently. -/
namespace Presentation.Choice.Saved
open WeakCL T Four Response Carrier Silent

variable {w b p q x y z t u : T} {n m : Nat}

/-- The same ordinary arguments on both sides. Only the second
    computation can already have reduced between consecutive inputs. -/
inductive Calls (w b : T) : T → T → Prop
  | init : Calls w b w b
  | more {p q : T} : Calls w b p q → (x : T) → Calls w b (p ⬝ x) (q ⬝ x)
  | reduce {p q t : T} : Calls w b p q → Red q t → Calls w b p t

/-- The index counts the constructors of the derivation. -/
inductive Image (w b : T) : Nat → T → T → Prop
  | k : Image w b 1 K K
  | s : Image w b 1 S S
  | i : Image w b 1 I I
  | free (j : Nat) : Image w b 1 (.var (j+1)) (.var (j+1))
  | letter : Image w b 1 Z w
  | app {n m : Nat} {x y p q : T} : Image w b n x p → Image w b m y q →
      Image w b (n+m+1) (x ⬝ y) (p ⬝ q)
  | save {n : Nat} {x p q : T} : Block x → Calls w b p q → Image w b n x q → Image w b (n+1) x p

theorem literal (d : x.Closed true) : ∃ n, Image w b n x x := by
  induction x with
  | K => exact ⟨_,.k⟩
  | S => exact ⟨_,.s⟩
  | I => exact ⟨_,.i⟩
  | var => cases d
  | app _ _ l r =>
    obtain ⟨_,f⟩ := l d.1
    obtain ⟨_,g⟩ := r d.2
    exact ⟨_,.app f g⟩

/-- Move a saved call over all remaining arguments of the redex.
    The recursive call uses the inner projection, with one save removed. -/
theorem advance (cw : w.Closed true) (cb : b.Closed true) (sb : Safe b)
    (e : Inert.Step [w,b] x y) (h : Image w b n x p) :
    ∃ q m, Red p q ∧ Image w b m y q := by
  induction n using Nat.strongRecOn generalizing x y p with
  | ind n ih =>
    have resume {l a f g} (lt : l < n) (block : Block a) (call : Calls w b f g)
        (d : Image w b l a g) (step : Inert.Step [w,b] a y) :
        ∃ q m, Red f q ∧ Image w b m y q := by
      obtain ⟨_,_,r,nextImage⟩ := ih l lt step d
      exact ⟨_,_,.refl,.save (block.step step) (.reduce call r) nextImage⟩
    cases h with
    | save v c h => exact resume (by omega) v c h e
    | k | s | i | free => cases e
    | letter =>
      cases e with
      | pick a =>
        simp only [List.mem_cons,List.not_mem_nil,or_false] at a
        rcases a with eq|eq
        · rw [eq]
          obtain ⟨_,j⟩ := literal (w := w) (b := b) cw
          exact ⟨_,_,.refl,j⟩
        · rw [eq]
          obtain ⟨_,j⟩ := literal (w := w) (b := b) cb
          exact ⟨_,_,.refl,.save ⟨_,sb,.same _⟩ .init j⟩
    | @app l r a c f g d v =>
      cases e with
      | left e =>
        obtain ⟨_,_,u,j⟩ := ih l (by omega) e d
        exact ⟨_,_,u.left _,.app j v⟩
      | right e =>
        obtain ⟨_,_,u,j⟩ := ih r (by omega) e v
        exact ⟨_,_,u.right _,.app d j⟩
      | i =>
        cases d with
        | i => exact ⟨_,_,.single (.i rfl),v⟩
        | save t k z =>
          exact resume (by omega) (t.app _) (.more k _) (.app z v) .i
      | k =>
        cases d with
        | save t k z =>
          exact resume (by omega) (t.app _) (.more k _) (.app z v) .k
        | app a1 a2 =>
          cases a1 with
          | k => exact ⟨_,_,.single .k,a2⟩
          | save t k z =>
            exact resume (by omega) ((t.app _).app _) ((k.more _).more _)
              (.app (.app z a2) v) .k
      | s =>
        cases d with
        | save t k z =>
          exact resume (by omega) (t.app _) (.more k _) (.app z v) .s
        | app a1 a2 =>
          cases a1 with
          | save t k z =>
            exact resume (by omega) ((t.app _).app _) ((k.more _).more _)
              (.app (.app z a2) v) .s
          | app a0 a =>
            cases a0 with
            | s => exact ⟨_,_,.single .s,.app (.app a v) (.app a2 v)⟩
            | save t k z =>
              exact resume (by omega) (((t.app _).app _).app _) (((k.more _).more _).more _)
                (.app (.app (.app z a) a2) v) .s

theorem project (cw : w.Closed true) (cb : b.Closed true) (sb : Safe b)
    (r : Inert.Path [w,b] x y) (h : Image w b n x p) :
    ∃ q m, Red p q ∧ Image w b m y q := by
  induction r generalizing n p with
  | refl => exact ⟨_,_,.refl,h⟩
  | cons e _ ih =>
    obtain ⟨_,_,u,j⟩ := advance cw cb sb e h
    obtain ⟨_,_,v,nextImage⟩ := ih j
    exact ⟨_,_,u.trans v,nextImage⟩

/-- The applied-variable endpoint test before and after projection. -/
def Guarded : T → Prop
  | .var n => n ≠ 1
  | a ⬝ c => a = .var 1 ∨ Guarded a ∧ Guarded c
  | _ => True

theorem guarded {r e : U} (h : Covered r e) : Guarded (view r) := by
  induction h with
  | atom j =>
    cases j using Fin.cases with
    | zero => trivial
    | succ j =>
      cases j using Fin.cases with
      | zero => trivial
      | succ j =>
        cases j using Fin.cases with
        | zero => trivial
        | succ j => exact Nat.zero_ne_one
  | app _ _ l r => exact Or.inr ⟨l,r⟩
  | use => exact Or.inl rfl

def Observed (p : T) : Prop := ∃ t, Red p t ∧ Protected t

/-- A local hypothesis on the two closed ordinary programs alone. -/
def Keeps (w b : T) : Prop :=
  ∀ l : List T, Observed (l.foldl T.app b) → Observed (l.foldl T.app w)

theorem Calls.observed (c : Calls w b p q) (h : Keeps w b) :
    Observed q → Observed p := by
  suffices ∀ l : List T, Observed (l.foldl T.app q) → Observed (l.foldl T.app p) from
    this []
  induction c with
  | init => exact h
  | more _ a ih => exact fun l => ih (a :: l)
  | reduce _ r ih =>
    rintro l ⟨_,u,d⟩
    exact ih l ⟨_,(liftArgs r l).trans u,d⟩

theorem Calls.freshRight (c : Calls w b p q) (cb : b.Closed true) (f : fresh p) :
    fresh q := by
  induction c with
  | init => exact .closed cb
  | more _ _ ih => exact ⟨ih f.1,f.2⟩
  | reduce _ r ih => exact (ih f).red r

theorem variableImage {j : Nat} (h : Image w b n (.var (j+1)) p) :
    p = .var (j+1) := by
  cases h with
  | free => rfl
  | save g => exact (g.ne trivial).elim

theorem fixedCall (h : Image w b n (.var 1 ⬝ .var 2) p) :
    p = .var 1 ⬝ .var 2 := by
  cases h with
  | save g => exact (g.ne trivial).elim
  | app a c => rw [variableImage a, variableImage c]

theorem recover (cw : w.Closed true) (cb : b.Closed true) (keep : Keeps w b)
    (img : Image w b n x p) (g : Guarded x) (f : fresh p) : Observed p := by
  induction img with
  | k => exact ⟨_,.refl,.k⟩
  | s => exact ⟨_,.refl,.s⟩
  | i => exact ⟨_,.refl,.i⟩
  | free => exact ⟨_,.refl,.other _ g⟩
  | letter => exact ⟨_,.refl,.closed cw⟩
  | app l r il ir =>
    rcases g with eq|⟨g₁,g₂⟩
    · subst_vars
      rw [variableImage l]
      exact ⟨_,.refl,.call f.2⟩
    · obtain ⟨_,a,u⟩ := il g₁ f.1
      obtain ⟨_,c,v⟩ := ir g₂ f.2
      exact ⟨_,(a.left _).trans (c.right _),.app u v⟩
  | save _ c _ ih => exact c.observed keep (ih g (c.freshRight cb f))

theorem initial (a : T) (cw : w.Closed true) :
    ∃ n t, Image w b n (view (put a)) t ∧ fresh t := by
  induction a with
  | var => exact ⟨_,_,.letter,.closed cw⟩
  | K => exact ⟨_,_,.k,trivial⟩
  | S => exact ⟨_,_,.s,trivial⟩
  | I => exact ⟨_,_,.i,trivial⟩
  | app _ _ l r =>
    obtain ⟨_,_,img,f⟩ := l
    obtain ⟨_,_,j,g⟩ := r
    exact ⟨_,_,.app img j,f,g⟩

theorem excludes (cw : w.Closed true) (cb : b.Closed true) (sb : Safe b)
    (keep : Keeps w b) : ¬ Passes (table [w,b]) := by
  rintro ⟨a,e,l,r,u,c⟩
  have pure : ∀ z ∈ [w,b], z.Closed true := by
    intro z mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> assumption
  obtain ⟨_,t,img,f⟩ := initial (b := b) a cw
  have j := Image.app img (.free 0)
  obtain ⟨_,_,s,h⟩ := project cw cb sb (viewPath pure l) (.app j (.free 1))
  rw [fixedCall h] at s
  obtain ⟨_,_,g,d⟩ := project cw cb sb (viewPath pure u) j
  have ft : fresh (t ⬝ .var 1) := ⟨f,show 1 ≠ 2 by decide⟩
  obtain ⟨_,m,v⟩ := recover cw cb keep d (guarded c) (ft.red g)
  obtain ⟨_,a',z⟩ := s.join ((g.left (.var 2)).trans (m.left _))
  rw [normal a'] at z
  exact unprotected ((v.app (.other 2 (by decide))).red z)

end Presentation.Choice.Saved
