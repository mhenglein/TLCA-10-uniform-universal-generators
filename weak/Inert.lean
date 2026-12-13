import Choice

/-! Weak SKI with a fresh constant represented by variable 0.
    An alternative is inserted as a single, closed subtree. -/
namespace Inert
open WeakCL T
open Shield (Dark)

inductive Step (ds : List T) : T → T → Prop
  | k {a b} : Step ds (K ⬝ a ⬝ b) a
  | s {a b c} : Step ds (S ⬝ a ⬝ b ⬝ c) (a ⬝ c ⬝ (b ⬝ c))
  | i {a} : Step ds (I ⬝ a) a
  | pick {d} : d ∈ ds → Step ds (.var 0) d
  | left {x y a} : Step ds x y → Step ds (x ⬝ a) (y ⬝ a)
  | right {a b x} : Step ds a b → Step ds (x ⬝ a) (x ⬝ b)

abbrev Path (ds : List T) := Star (Step ds)

variable {ds : List T} {x y a b z : T}

theorem ordinary (p : Red x y) : Path ds x y := by
  refine p.map id ?_
  intro _ _ e
  induction e with
  | k => exact .k
  | s => exact .s
  | i => exact .i
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem pureStep (e : Step ds x y) (h : x.Closed true) :
    WeakCL.Step true x y ∧ y.Closed true := by
  induction e with
  | k => exact ⟨.k,h.1.2⟩
  | s => exact ⟨.s,⟨h.1.1.2,h.2⟩,h.1.2,h.2⟩
  | i => exact ⟨.i rfl,h.2⟩
  | pick => cases h
  | left _ ih => exact ⟨.left (ih h.1).1,(ih h.1).2,h.2⟩
  | right _ ih => exact ⟨.right (ih h.2).1,h.1,(ih h.2).2⟩

def Safe (ds : List T) := ∀ d ∈ ds, d.Closed true ∧ Dark d

/-- A painted subtree x is a reduct of its recorded source d. Its
    external image is a single variable even when x is an application. -/
inductive Paint (ds : List T) : T → T → Prop
  | k : Paint ds K K
  | s : Paint ds S S
  | i : Paint ds I I
  | var (j) : Paint ds (.var j) (.var j)
  | app {x y a b : T} : Paint ds x y → Paint ds a b → Paint ds (x ⬝ a) (y ⬝ b)
  | block {d x : T} : d ∈ ds → Red d x → x.Closed true → Dark x → Paint ds x (.var 0)

theorem plain (ds : List T) (x : T) : Paint ds x x := by
  induction x with
  | K => exact .k
  | S => exact .s
  | I => exact .i
  | var => exact .var _
  | app _ _ l r => exact .app l r

theorem Paint.split (p : Paint ds (x ⬝ a) z) (h : ¬ Dark (x ⬝ a)) :
    ∃ y b, z = y ⬝ b ∧ Paint ds x y ∧ Paint ds a b := by
  cases p with
  | block _ _ _ d => exact (h d).elim
  | app l r => exact ⟨_,_,rfl,l,r⟩

private theorem inside {d : T} (m : d ∈ ds) (r : Red d x) (c : x.Closed true)
    (h : Dark x) (e : Step ds x y) : ∃ w, Red (.var 0) w ∧ Paint ds y w := by
  obtain ⟨s,u⟩ := pureStep e c
  exact ⟨_,.refl,.block m (r.trans (.single s)) u (h.red (.single s))⟩

theorem advance (safe : Safe ds) (e : Step ds x y) (p : Paint ds x z) :
    ∃ w, Red z w ∧ Paint ds y w := by
  induction e generalizing z with
  | k =>
    cases p with
    | block m r c h => exact inside m r c h .k
    | app l _ =>
      obtain ⟨_,_,rfl,g,v⟩ := l.split Shield.notK1
      cases g with
      | block _ _ _ h => exact (Shield.notK h).elim
      | k => exact ⟨_,.single .k,v⟩
  | s =>
    cases p with
    | block m r c h => exact inside m r c h .s
    | app l w =>
      obtain ⟨_,_,rfl,g,v⟩ := l.split Shield.notS2
      obtain ⟨_,_,rfl,f,u⟩ := g.split Shield.notS1
      cases f with
      | block _ _ _ h => exact (Shield.notS h).elim
      | s => exact ⟨_,.single .s,.app (.app u w) (.app v w)⟩
  | i =>
    cases p with
    | block m r c h => exact inside m r c h .i
    | app l w =>
      cases l with
      | block _ _ _ h => exact (Shield.notI h).elim
      | i => exact ⟨_,.single (.i rfl),w⟩
  | pick m =>
    cases p with
    | block _ _ c _ => cases c
    | var => exact ⟨_,.refl,.block m .refl (safe _ m).1 (safe _ m).2⟩
  | left e ih =>
    cases p with
    | block m r c h => exact inside m r c h (.left e)
    | app l r =>
      obtain ⟨_,s,w⟩ := ih l
      exact ⟨_,s.left _,.app w r⟩
  | right e ih =>
    cases p with
    | block m r c h => exact inside m r c h (.right e)
    | app l r =>
      obtain ⟨_,s,w⟩ := ih r
      exact ⟨_,s.right _,.app l w⟩

theorem project (safe : Safe ds) (p : Path ds x y) (h : Paint ds x z) :
    ∃ w, Red z w ∧ Paint ds y w := by
  induction p generalizing z with
  | refl => exact ⟨_,.refl,h⟩
  | cons e _ ih =>
    obtain ⟨_,g,t⟩ := advance safe e h
    obtain ⟨_,r,u⟩ := ih t
    exact ⟨_,g.trans r,u⟩



/-- Possible images of a fixed sibling form a finite set. Overcounting
    by allowing a block to start at any node costs nothing here. -/
def images : T → List T
  | .app f a => .var 0 :: (images f).flatMap fun y => (images a).map (y ⬝ ·)
  | t => [.var 0,t]

theorem Paint.mem (p : Paint ds x y) : y ∈ images x := by
  induction p with
  | app _ _ l r =>
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_,l,List.mem_map.mpr ⟨_,r,rfl⟩⟩)
  | @block _ t => cases t <;> simp [images]
  | _ => simp [images]

theorem rigidK (p : Paint ds K y) : y = K := by
  cases p with
  | k => rfl
  | block _ _ _ h => exact (Shield.notK h).elim

theorem rigidPayload {i : Nat} (p : Paint ds (payload i) y) : y = payload i := by
  induction i generalizing y with
  | zero =>
    cases p with
    | s => rfl
    | block _ _ _ h => exact (Shield.notS h).elim
  | succ _ ih =>
    obtain ⟨_,_,rfl,f,a⟩ := p.split Shield.notK1
    rw [rigidK f,ih a]
    rfl

theorem rigidMarker {i : Nat} (p : Paint ds (marker i) y) : y = marker i := by
  have awake : ¬ Dark (marker i) := fun d => Shield.notK (d.red (.single .k))
  obtain ⟨_,_,rfl,f,a⟩ := p.split awake
  obtain ⟨_,_,rfl,g,u⟩ := f.split Shield.notK1
  rw [rigidK g,rigidK u,rigidPayload a]
  rfl

def Bounded (P : T → Prop) := ∀ C : Ctx, Bdd fun i => P (C.plug (marker i))

theorem skiBound (x : T) : Bounded (Red x) := by
  intro C
  obtain ⟨k,h⟩ := RankProof.markerBound x C
  exact ⟨k,h true⟩

private theorem fromBlock (ds : List T) (C : Ctx) :
    Bdd fun i => ∃ d ∈ ds, Red d (C.plug (marker i)) :=
  Bdd.list fun d _ => skiBound d C

/-- At a block covering the hole, the remaining address has a fixed
    source from ds. At an application, keep the chosen child and
    absorb the finitely many possible other children into P. -/
theorem through (ds : List T) {P : T → Prop} (g : Bounded P) :
    Bounded (fun t => ∃ y, Paint ds t y ∧ P y) := by
  intro C
  induction C generalizing P with
  | hole =>
    apply (g .hole).mono
    rintro i ⟨_,p,h⟩
    rwa [rigidMarker p] at h
  | left C a ih =>
    have each (b : T) : Bdd (fun i => ∃ y, Paint ds (C.plug (marker i)) y ∧ P (y ⬝ b)) :=
      ih (P := fun y => P (y ⬝ b)) fun E => g (.left E b)
    have opts := Bdd.list (l := images a) (p := fun b i =>
      ∃ y, Paint ds (C.plug (marker i)) y ∧ P (y ⬝ b)) fun b _ => each b
    apply ((fromBlock ds (.left C a)).union opts).mono
    rintro i ⟨_,p,h⟩
    cases p with
    | block m r _ _ => exact .inl ⟨_,m,r⟩
    | app l r => exact .inr ⟨_,r.mem,_,l,h⟩
  | right a C ih =>
    have each (b : T) : Bdd (fun i => ∃ y, Paint ds (C.plug (marker i)) y ∧ P (b ⬝ y)) :=
      ih (P := fun y => P (b ⬝ y)) fun E => g (.right b E)
    have opts := Bdd.list (l := images a) (p := fun b i =>
      ∃ y, Paint ds (C.plug (marker i)) y ∧ P (b ⬝ y)) fun b _ => each b
    apply ((fromBlock ds (.right a C)).union opts).mono
    rintro i ⟨_,p,h⟩
    cases p with
    | block m r _ _ => exact .inl ⟨_,m,r⟩
    | app l r => exact .inr ⟨_,l.mem,_,r,h⟩

theorem markerBound (safe : Safe ds) (x : T) : Bounded (Path ds x) := by
  intro C
  apply (through ds (skiBound x) C).mono
  intro i r
  obtain ⟨_,h,p⟩ := project safe r (plain ds x)
  exact ⟨_,p,h⟩

end Inert
