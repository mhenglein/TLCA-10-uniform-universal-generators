import SelectedLabel

/-! Pull a marked prefix back to the deterministic head answer. -/
namespace Selected
open WeakCL T Reading

variable {a b x y z u v t : T} {i j : Nat} {f : Nat → T}

theorem ordinary (r : Heads x y) : Red x y := by
  apply r.map id
  intro s t h
  change Step true s t
  induction h with
  | k => exact .k
  | s => exact .s
  | i => exact .i rfl
  | left _ ih => exact .left ih

theorem winner (r : Red x y) (h : tip y = .var i) (e : Red x z) :
    ∃ v, Heads z v ∧ tip v = .var i := by
  obtain ⟨_,s,p⟩ := r.join e
  obtain ⟨_,a,b⟩ := Presentation.HeadBound.project p
  have g := spineOfIdle (Call.idle ⟨i,h⟩) s
  exact ⟨_,a,(sameTip b).trans ((sameTip g).symm.trans h)⟩

theorem headUnique (r : Heads x a) (d : Call a) (p : Heads x b) (c : Call b) :
    a = b := by
  rcases r.comparable p with q | q
  · cases q with
    | refl => rfl
    | cons e => exact (d.idle ⟨_,e⟩).elim
  · cases q with
    | refl => rfl
    | cons e => exact (c.idle ⟨_,e⟩).elim

theorem components (r : Heads x a) (c : Call a) (p : Red x b) (d : Call b) :
    Spine Red a b := by
  obtain ⟨_,h,s⟩ := Presentation.HeadBound.project p
  obtain ⟨i,e⟩ := d
  have g := headUnique r c h ⟨i,(sameTip s).trans e⟩
  exact g.symm ▸ s

theorem Part.tip_eq (q : Part a b) : tip a = tip b := by
  induction q with
  | here => rfl
  | more _ ih => exact ih

/-- Each variable leaf in q names a whole call in the reduct t.
One label j wins. The arguments already present in its call f j
are reducts of the corresponding initial arguments of the head answer a.
Every further reduction of q still has j as its head answer. -/
theorem selected {q : T} (path : Heads x a) (ans : tip a = .var i)
    (e : Red x t) (labels : Label f q t) :
    ∃ j u, Part u a ∧ Spine Red u (f j) ∧ tip (f j) = .var i ∧
      ∀ b, Red q b → ∃ w, Heads b w ∧ tip w = .var j := by
  obtain ⟨_,run,last⟩ := winner (ordinary path) ans e
  obtain ⟨_,p,m⟩ := reflectRun run labels
  obtain ⟨j,h,l⟩ := fromLabel m ⟨_,last⟩
  have s := components path ⟨_,ans⟩ (e.trans (ordinary run)) ⟨_,last⟩
  obtain ⟨_,part,point⟩ := fromSpine l s
  exact ⟨j,_,part,point,l.tip_eq.trans last,fun _ r => winner (ordinary p) h r⟩

end Selected
