import Choice

/-! Literal reductions for the two computation heads of the four-letter table.
    E's printing rules are parameters. Only K and U fire in these proofs. -/
namespace Presentation.Choice.Pack
open WeakCL

abbrev T := Term 4
abbrev B : T := .sym 0
abbrev K : T := .sym 1
abbrev E : T := .sym 2
abbrev U : T := .sym 3
abbrev Row := List (Tree 4 (Fin 2))

def lift (t : T) : Tree 4 (Fin 5) := match t with
  | .sym j => .sym j
  | .param _ => .sym 1
  | .app f a => lift f ◇ lift a

theorem constSub (s : Fin 5 → T) (t : T) (h : t.Closed) : subst s (lift t) = t := by
  induction t with
  | param => cases h
  | sym => rfl
  | app _ _ l r => simp only [lift,subst,l h.1,r h.2]

def uBody (lib : T) : Tree 4 (Fin 5) :=
  .param 4 ◇ lift lib ◇ (.param 3 ◇ .param 0) ◇ (.param 2 ◇ .param 1) ◇ .sym 1

def system (row : Row) (l r : T) : System 4 :=
  ⟨Fin.cases 1 (Fin.cases 2 (Fin.cases 2 (fun _ => 5))),
    Fin.cases [] (Fin.cases [.param (1 : Fin 2)] (Fin.cases row (fun _ => [uBody l,uBody r])))⟩

variable {l r lib a b c x y z : T} {row : Row}
abbrev Goes (row : Row) (l r : T) := Path (system row l r)

theorem drop (a b : T) : Goes row l r (K ◇ a ◇ b) a := by
  let σ : Fin 2 → T := Fin.cases b (fun _ => a)
  exact .single (.fire (R := system row l r) 1 σ (r := .param (1 : Fin 2)) (.head _))

theorem fetch (h : lib.Closed) (v : lib = l ∨ lib = r) (t f g b c : T) :
    Goes row l r (U ◇ t ◇ f ◇ g ◇ b ◇ c) (t ◇ lib ◇ (f ◇ c) ◇ (g ◇ b) ◇ K) := by
  let σ : Fin 5 → T := Fin.cases c (Fin.cases b (Fin.cases g (Fin.cases f (fun _ => t))))
  have mem : uBody lib ∈ (system row l r).bodies 3 := by
    rcases v with rfl|rfl
    · exact .head _
    · exact .tail _ (.head _)
  have e := Step.fire (R := system row l r) 3 σ mem
  change Step _ _ (subst σ (uBody lib)) at e
  simp only [uBody,subst,constSub σ lib h] at e
  exact .single e

def I := U ◇ (K ◇ K) ◇ K ◇ K ◇ K
def J := U ◇ (K ◇ (K ◇ K)) ◇ K
def P := U ◇ (K ◇ J) ◇ I ◇ I

/-- After fixing any available library, the discarded body needs no computation. -/
theorem admin (h : l.Closed) (t f g b c : T) :
    Goes row l r (U ◇ (K ◇ t) ◇ f ◇ g ◇ b ◇ c) (t ◇ (f ◇ c) ◇ (g ◇ b) ◇ K) :=
  (fetch h (.inl rfl) _ _ _ _ _).trans (pair (pair (pair (drop _ _) .refl) .refl) .refl)

theorem identity (h : l.Closed) (x : T) : Goes row l r (I ◇ x) x :=
  (admin h K K K K x).trans ((pair (drop _ _) .refl).trans (drop _ _))

theorem discard (h : l.Closed) (g b c : T) : Goes row l r (J ◇ g ◇ b ◇ c) (g ◇ b) :=
  (admin h (K ◇ K) K g b c).trans ((pair (pair (drop _ _) .refl) .refl).trans (drop _ _))

theorem token (h : l.Closed) (w f : T) : Goes row l r (P ◇ w ◇ f) (f ◇ w) :=
  (admin h J I I w f).trans ((discard h _ _ _).trans (pair (identity h f) (identity h w)))

def useRight (f g : T) := U ◇ (K ◇ (J ◇ (J ◇ f))) ◇ g ◇ K ◇ K
def useLeft (g f : T) := U ◇ (K ◇ J) ◇ g ◇ (K ◇ f) ◇ K

theorem right (h : l.Closed) (f g x : T) : Goes row l r (useRight f g ◇ x) (f ◇ (g ◇ x)) :=
  (admin h _ _ _ _ _).trans ((pair (discard h _ _ _) .refl).trans (discard h _ _ _))

theorem left (h : l.Closed) (g f x : T) : Goes row l r (useLeft g f ◇ x) (g ◇ x ◇ f) :=
  (admin h J g (K ◇ f) K x).trans ((discard h _ _ _).trans (pair .refl (drop _ _)))

def bracket : Pattern 4 → T
  | .hole => I
  | .fixed t => K ◇ t
  | .app p q =>
    if holes p = 0 then
      if holes q = 0 then K ◇ (p.fill K ◇ q.fill K)
      else useRight (p.fill K) (bracket q)
    else useLeft (bracket p) (q.fill K)

theorem unaffected (p : Pattern 4) (d : holes p = 0) (x : T) : p.fill K = p.fill x := by
  induction p with
  | fixed => rfl
  | hole => cases d
  | app _ _ f g =>
    rw [holes] at d
    simp only [Pattern.fill,f (by omega),g (by omega)]

/-- A single affine binder, with other free variables allowed. -/
theorem substitute (h : l.Closed) (p : Pattern 4) (d : holes p ≤ 1) (x : T) :
    Goes row l r (bracket p ◇ x) (p.fill x) := by
  induction p with
  | hole => exact identity h x
  | fixed t => exact drop t x
  | app p q f g =>
    rw [holes] at d
    rw [bracket,Pattern.fill]
    split
    · next u =>
      rw [unaffected p u x]
      split
      · next v =>
        rw [unaffected q v x]
        exact drop _ _
      · exact (right h _ _ _).trans (pair .refl (g (by omega)))
    · rw [unaffected q (by omega) x]
      exact (left h _ _ _).trans (pair (f (by omega)) .refl)

def shield : Nat → T → T
  | 0, x => x
  | n+1, x => K ◇ shield n x

def under : Nat → Pattern 4 → Pattern 4
  | 0, p => p
  | n+1, p => .app (.fixed K) (under n p)

theorem underFill (n : Nat) (p : Pattern 4) (x : T) :
    (under n p).fill x = shield n (p.fill x) := by
  induction n with
  | zero => rfl
  | succ _ ih => simp only [under,Pattern.fill,ih,shield]

theorem underCount (n : Nat) (p : Pattern 4) : holes (under n p) = holes p := by
  induction n with
  | zero => rfl
  | succ _ ih => simp only [under,holes,ih,Nat.zero_add]

def feed (x : T) (xs : List T) := xs.foldl Tree.app x

theorem feedAppend (xs ys : List T) (x : T) :
    feed x (xs ++ ys) = feed (feed x xs) ys := List.foldl_append

theorem feedLift (p : Goes row l r x y) (xs : List T) :
    Goes row l r (feed x xs) (feed y xs) := by
  induction xs generalizing x y with
  | nil => exact p
  | cons _ _ ih => exact ih (pair p .refl)

theorem skip (xs : List T) (x : T) : Goes row l r (feed (shield xs.length x) xs) x := by
  induction xs with
  | nil => exact .refl
  | cons a xs ih => exact (feedLift (drop (shield xs.length x) a) xs).trans ih

def selector (i j : Nat) := shield i (bracket (under j .hole))

theorem select (h : l.Closed) (xs ys : List T) (x : T) :
    Goes row l r (feed (selector xs.length ys.length) (xs ++ x :: ys)) x := by
  rw [feedAppend]
  have e := substitute (row := row) (r := r) h (under ys.length .hole)
    (by rw [underCount]; exact Nat.le_refl _) x
  rw [underFill] at e
  exact (feedLift (skip xs _) (x::ys)).trans ((feedLift e ys).trans (skip ys x))

def menu (xs : List T) := xs.foldl (fun p x => .app p (.fixed x)) (.hole : Pattern 4)
def library (xs : List T) := bracket (menu xs)

theorem menuSpec (xs : List T) (x : T) :
    holes (menu xs) = 1 ∧ (menu xs).fill x = feed x xs := by
  suffices ∀ p : Pattern 4, let q := xs.foldl (fun t u => .app t (.fixed u)) p
      holes q = holes p ∧ q.fill x = feed (p.fill x) xs from this .hole
  intro p
  induction xs generalizing p with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih => exact ih (.app p (.fixed a))

def lookup (i j : Nat) :=
  U ◇ bracket (under 3 (.app .hole (.fixed (selector i j)))) ◇ K ◇ K ◇ K ◇ K

theorem readSlot (h : l.Closed) (xs ys : List T) (x : T)
    (closed : (library (xs ++ x :: ys)).Closed)
    (v : library (xs ++ x :: ys) = l ∨ library (xs ++ x :: ys) = r) :
    Goes row l r (lookup xs.length ys.length) x := by
  let sel := selector xs.length ys.length
  let args := xs ++ x :: ys
  have sub := substitute (row := row) (r := r) h (under 3 (.app .hole (.fixed sel)))
    (by rw [underCount]; exact Nat.le_refl _) (library args)
  rw [underFill,Pattern.fill,Pattern.fill,Pattern.fill] at sub
  have u := substitute (row := row) (r := r) h (menu args)
    (Nat.le_of_eq (menuSpec args sel).1) sel
  rw [(menuSpec args sel).2] at u
  refine (fetch closed v (bracket (under 3 (.app .hole (.fixed sel)))) K K K K).trans ?_
  refine (pair (pair (pair sub .refl) .refl) .refl).trans ?_
  exact (skip [K ◇ K,K ◇ K,K] (library args ◇ sel)).trans
    (u.trans (select h xs ys x))

theorem closedBracket (p : Pattern 4) (h : (p.fill K).Closed) : (bracket p).Closed := by
  induction p with
  | fixed => exact ⟨trivial,h⟩
  | hole => exact ⟨⟨⟨⟨trivial,trivial,trivial⟩,trivial⟩,trivial⟩,trivial⟩
  | app p q f g =>
    have j : J.Closed := ⟨⟨trivial,trivial,trivial,trivial⟩,trivial⟩
    rw [bracket]
    split
    · split
      · exact ⟨trivial,h⟩
      · exact ⟨⟨⟨⟨trivial,trivial,j,j,h.1⟩,g h.2⟩,trivial⟩,trivial⟩
    · exact ⟨⟨⟨⟨trivial,trivial,j⟩,f h.1⟩,trivial,h.2⟩,trivial⟩

theorem closedFeed (xs : List T) (h : ∀ t ∈ xs, t.Closed) (x : T) (d : x.Closed) :
    (feed x xs).Closed := by
  induction xs generalizing x with
  | nil => exact d
  | cons a xs ih =>
    exact ih (fun y e => h y (.tail _ e)) (x ◇ a) ⟨d,h a (.head _)⟩

theorem closedLibrary (xs : List T) (h : ∀ t ∈ xs, t.Closed) : (library xs).Closed := by
  apply closedBracket
  rw [(menuSpec xs K).2]
  exact closedFeed xs h K trivial

/-- Two choices of a handler, with arbitrarily many other slots. -/
theorem both (xs ys : List T) (a b : T) (ca : a.Closed) (cb : b.Closed)
    (h : ∀ t ∈ xs ++ ys, t.Closed) (row : Row) :
    let R := system row (library (xs ++ a :: ys)) (library (xs ++ b :: ys))
    Path R (lookup xs.length ys.length) a ∧ Path R (lookup xs.length ys.length) b := by
  have ok (x : T) (c : x.Closed) : (library (xs ++ x :: ys)).Closed := by
    apply closedLibrary
    intro t e
    simp only [List.mem_append,List.mem_cons] at e
    rcases e with w|rfl|w
    · exact h t (List.mem_append.mpr (.inl w))
    · exact c
    · exact h t (List.mem_append.mpr (.inr w))
  exact ⟨readSlot (ok a ca) xs ys a (ok a ca) (.inl rfl),
    readSlot (ok a ca) xs ys b (ok b cb) (.inr rfl)⟩

theorem examplePair (row : Row) :
    let R := system row (library [B,E,K]) (library [B,U,K])
    Path R (lookup 1 1) E ∧ Path R (lookup 1 1) U := by
  apply both [B] [K] E U trivial trivial _ row
  intro t e
  simp only [List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl <;> trivial

end Presentation.Choice.Pack
