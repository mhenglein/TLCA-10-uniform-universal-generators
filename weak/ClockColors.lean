import WeakCL.Development

/-! Inert variables 0,1,2 represent black K,S,I. A white round is
    ordinary SKI reduction on these marked terms. Mixed rounds can
    contract either color, propagating each residual with its color. -/
namespace Clock
open WeakCL T
variable {x y z a b c : T} {m n : Bool}

def erase : T → T
  | .var 0 => K
  | .var 1 => S
  | .var 2 => I
  | .var (i+3) => .var i
  | u ⬝ v => erase u ⬝ erase v
  | t => t

def paint : T → T
  | K => .var 0
  | S => .var 1
  | I => .var 2
  | .var i => .var (i+3)
  | u ⬝ v => paint u ⬝ paint v

theorem erasePaint (t : T) : erase (paint t) = t := by
  induction t with
  | app _ _ l r => simp only [paint, erase, l, r]
  | _ => rfl

theorem eraseClosed (h : x.Closed true) : erase x = x := by
  induction x with
  | var => cases h
  | app _ _ l r => simp only [erase, l h.1, r h.2]
  | _ => rfl

inductive Round (mixed : Bool) : T → T → Prop where
  | refl {x : T} : Round mixed x x
  | app {a x b y : T} : Round mixed a x → Round mixed b y → Round mixed (a ⬝ b) (x ⬝ y)
  | k {a b : T} : Round mixed (K ⬝ a ⬝ b) a
  | s {a b c : T} : Round mixed (S ⬝ a ⬝ b ⬝ c) (a ⬝ c ⬝ (b ⬝ c))
  | i {a : T} : Round mixed (I ⬝ a) a
  | bk {a b : T} : mixed = true → Round mixed (.var 0 ⬝ a ⬝ b) a
  | bs {a b c : T} : mixed = true → Round mixed (.var 1 ⬝ a ⬝ b ⬝ c) (a ⬝ c ⬝ (b ⬝ c))
  | bi {a : T} : mixed = true → Round mixed (.var 2 ⬝ a) a

abbrev Run (m : Bool) := Star (Round m)

theorem white {x y : T} : Run false x y ↔ Red x y := by
  constructor
  · intro h
    apply h.bind
    intro u v e
    induction e with
    | refl => exact .refl
    | app _ _ p q => exact Steps.app p q
    | k => exact .single .k
    | s => exact .single .s
    | i => exact .single (.i rfl)
    | bk e | bs e | bi e => cases e
  · intro h
    exact h.map id (by
      intro u v e
      change Round false u v
      induction e with
      | k => exact .k
      | s => exact .s
      | i => exact .i
      | left _ ih => exact .app ih .refl
      | right _ ih => exact .app .refl ih)

theorem Round.eraseRed (h : Round m x y) : Red (erase x) (erase y) := by
  induction h with
  | refl => exact .refl
  | app _ _ l r => exact l.app r
  | k | bk => exact .single .k
  | s | bs => exact .single .s
  | i | bi => exact .single (.i rfl)

theorem forget (p : Run m x y) : Red (erase x) (erase y) := by
  induction p with
  | refl => exact .refl
  | cons e _ ih => exact e.eraseRed.trans ih

/- The same three root overlaps apply in both colors. Any strict
   substep in a redex acts in an argument of its head primitive. -/
private theorem kPeak (p : Round n (K ⬝ a ⬝ b) y) :
    ∃ z, Round n a z ∧ Round m y z := by
  cases p with
  | refl => exact ⟨_,.refl,.k⟩
  | k => exact ⟨_,.refl,.refl⟩
  | app f _ =>
    cases f with
    | refl => exact ⟨_,.refl,.k⟩
    | app h r => cases h; exact ⟨_,r,.k⟩

private theorem sPeak (p : Round n (S ⬝ a ⬝ b ⬝ c) y) :
    ∃ z, Round n (a ⬝ c ⬝ (b ⬝ c)) z ∧ Round m y z := by
  cases p with
  | refl => exact ⟨_,.refl,.s⟩
  | s => exact ⟨_,.refl,.refl⟩
  | app f r =>
    cases f with
    | refl => exact ⟨_,.app (.app .refl r) (.app .refl r),.s⟩
    | app g q =>
      cases g with
      | refl => exact ⟨_,.app (.app .refl r) (.app q r),.s⟩
      | app h p => cases h; exact ⟨_,.app (.app p r) (.app q r),.s⟩

private theorem iPeak (p : Round n (I ⬝ a) y) :
    ∃ z, Round n a z ∧ Round m y z := by
  cases p with
  | refl => exact ⟨_,.refl,.i⟩
  | i => exact ⟨_,.refl,.refl⟩
  | app h p => cases h; exact ⟨_,p,.i⟩

private theorem bkPeak (e : m = true) (p : Round n (.var 0 ⬝ a ⬝ b) y) :
    ∃ z, Round n a z ∧ Round m y z := by
  cases p with
  | refl => exact ⟨_,.refl,.bk e⟩
  | bk => exact ⟨_,.refl,.refl⟩
  | app f _ =>
    cases f with
    | refl => exact ⟨_,.refl,.bk e⟩
    | app h r => cases h; exact ⟨_,r,.bk e⟩

private theorem bsPeak (e : m = true) (p : Round n (.var 1 ⬝ a ⬝ b ⬝ c) y) :
    ∃ z, Round n (a ⬝ c ⬝ (b ⬝ c)) z ∧ Round m y z := by
  cases p with
  | refl => exact ⟨_,.refl,.bs e⟩
  | bs => exact ⟨_,.refl,.refl⟩
  | app f r =>
    cases f with
    | refl => exact ⟨_,.app (.app .refl r) (.app .refl r),.bs e⟩
    | app g q =>
      cases g with
      | refl => exact ⟨_,.app (.app .refl r) (.app q r),.bs e⟩
      | app h p => cases h; exact ⟨_,.app (.app p r) (.app q r),.bs e⟩

private theorem biPeak (e : m = true) (p : Round n (.var 2 ⬝ a) y) :
    ∃ z, Round n a z ∧ Round m y z := by
  cases p with
  | refl => exact ⟨_,.refl,.bi e⟩
  | bi => exact ⟨_,.refl,.refl⟩
  | app h p => cases h; exact ⟨_,p,.bi e⟩

theorem square (d : Round m x y) (e : Round n x z) :
    ∃ t, Round n y t ∧ Round m z t := by
  induction d generalizing z with
  | refl => exact ⟨_,e,.refl⟩
  | k => exact kPeak e
  | s => exact sPeak e
  | i => exact iPeak e
  | bk g => exact bkPeak g e
  | bs g => exact bsPeak g e
  | bi g => exact biPeak g e
  | app f a l r =>
    cases e with
    | refl => exact ⟨_,.refl,.app f a⟩
    | app p q =>
      obtain ⟨_,u,i⟩ := l p
      obtain ⟨_,v,j⟩ := r q
      exact ⟨_,.app u v,.app i j⟩
    | k =>
      obtain ⟨_,u,v⟩ := kPeak (m := n) (.app f a)
      exact ⟨_,v,u⟩
    | s =>
      obtain ⟨_,u,v⟩ := sPeak (m := n) (.app f a)
      exact ⟨_,v,u⟩
    | i =>
      obtain ⟨_,u,v⟩ := iPeak (m := n) (.app f a)
      exact ⟨_,v,u⟩
    | bk g =>
      obtain ⟨_,u,v⟩ := bkPeak g (.app f a)
      exact ⟨_,v,u⟩
    | bs g =>
      obtain ⟨_,u,v⟩ := bsPeak g (.app f a)
      exact ⟨_,v,u⟩
    | bi g =>
      obtain ⟨_,u,v⟩ := biPeak g (.app f a)
      exact ⟨_,v,u⟩

theorem strip (d : Round m x y) (e : Run n x z) :
    ∃ t, Run n y t ∧ Round m z t := by
  induction e generalizing y with
  | refl => exact ⟨_,.refl,d⟩
  | cons a _ ih =>
    obtain ⟨_,b,c⟩ := square d a
    obtain ⟨_,f,g⟩ := ih c
    exact ⟨_,.cons b f,g⟩

theorem commute (d : Red x y) (e : Run true x z) :
    ∃ t, Run true y t ∧ Red z t := by
  rw [← white] at d
  induction d generalizing z with
  | refl => exact ⟨_,e,.refl⟩
  | cons b _ ih =>
    obtain ⟨_,f,g⟩ := strip b e
    obtain ⟨_,r,s⟩ := ih f
    exact ⟨_,r,(white.mp (.single g)).trans s⟩

private theorem peel (h : erase x = a ⬝ b) :
    ∃ f u, x = f ⬝ u ∧ erase f = a ∧ erase u = b := by
  cases x with
  | app f u => exact ⟨f,u,rfl,T.app.inj h⟩
  | var j => match j with
    | 0 | 1 | 2 | _+3 => cases h
  | _ => cases h

private theorem atoms (x : T) :
    (erase x = K → x = K ∨ x = .var 0) ∧
    (erase x = S → x = S ∨ x = .var 1) ∧
    (erase x = I → x = I ∨ x = .var 2) ∧
    (∀ i, erase x = .var i → x = .var (i+3)) := by
  cases x with
  | var j => match j with
    | 0 | 1 | 2 | _+3 => simp [erase]
  | _ => simp [erase]

theorem liftStep (p : Step true a b) (h : erase x = a) :
    ∃ y, Round true x y ∧ erase y = b := by
  induction p generalizing x with
  | left _ ih =>
    obtain ⟨_,_,rfl,e,f⟩ := peel h
    obtain ⟨z,d,rfl⟩ := ih e
    exact ⟨_,.app d .refl,congrArg (erase z ⬝ ·) f⟩
  | right _ ih =>
    obtain ⟨_,_,rfl,e,f⟩ := peel h
    obtain ⟨z,d,rfl⟩ := ih f
    exact ⟨_,.app .refl d,congrArg (· ⬝ erase z) e⟩
  | k =>
    obtain ⟨_,_,rfl,e,_⟩ := peel h
    obtain ⟨_,_,rfl,f,g⟩ := peel e
    rcases (atoms _).1 f with rfl | rfl
    · exact ⟨_,.k,g⟩
    · exact ⟨_,.bk rfl,g⟩
  | s =>
    obtain ⟨_,_,rfl,e,rfl⟩ := peel h
    obtain ⟨_,_,rfl,f,rfl⟩ := peel e
    obtain ⟨_,_,rfl,g,rfl⟩ := peel f
    rcases (atoms _).2.1 g with rfl | rfl
    · exact ⟨_,.s,rfl⟩
    · exact ⟨_,.bs rfl,rfl⟩
  | i =>
    obtain ⟨_,_,rfl,e,f⟩ := peel h
    rcases (atoms _).2.2.1 e with rfl | rfl
    · exact ⟨_,.i,f⟩
    · exact ⟨_,.bi rfl,f⟩

theorem liftPath (p : Red a b) (h : erase x = a) :
    ∃ y, Run true x y ∧ erase y = b := by
  induction p generalizing x with
  | refl => exact ⟨_,.refl,h⟩
  | cons e _ ih =>
    obtain ⟨_,d,f⟩ := liftStep e h
    obtain ⟨_,r,g⟩ := ih f
    exact ⟨_,.cons d r,g⟩

/-- Only a finite set of colored endpoints can erase to a fixed tree. -/
theorem fibers (t : T) : ∃ ys : List T, ∀ x, erase x = t → x ∈ ys := by
  induction t with
  | K =>
    refine ⟨[K,.var 0],fun x h => ?_⟩
    rcases (atoms x).1 h with rfl | rfl <;> simp
  | S =>
    refine ⟨[S,.var 1],fun x h => ?_⟩
    rcases (atoms x).2.1 h with rfl | rfl <;> simp
  | I =>
    refine ⟨[I,.var 2],fun x h => ?_⟩
    rcases (atoms x).2.2.1 h with rfl | rfl <;> simp
  | var i =>
    exact ⟨[.var (i+3)], fun x h => List.mem_singleton.mpr ((atoms x).2.2.2 _ h)⟩
  | app _ _ l r =>
    obtain ⟨fs,u⟩ := l
    obtain ⟨as,v⟩ := r
    refine ⟨fs.flatMap fun f => as.map (T.app f),fun x h => ?_⟩
    obtain ⟨f,a,rfl,p,q⟩ := peel h
    exact List.mem_flatMap.mpr ⟨f,u f p,List.mem_map.mpr ⟨a,v a q,rfl⟩⟩
end Clock
