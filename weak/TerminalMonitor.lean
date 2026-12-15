import Machine

/-!
An ordinary SKI calculation with two commands. The first test places the
result behind the dark loop. Later commands are still visible to its right.
Words are written with their latest command first.
-/
namespace Terminal
open WeakCL T Presentation Presentation.Choice Four
open Machine (E v lam lam_closed fire x3 x4)

def push := Machine.cons ⬝ Machine.tag (0 : Machine.Digit)
def num (n : Nat) := Machine.pack (List.replicate n 0)

theorem next_num (n : Nat) : push ⬝ num n = num (n+1) := by
  simp only [num, List.replicate_succ]
  rfl

theorem num_closed (n : Nat) : (num n).Closed true := Machine.pack_closed _

theorem push_closed : push.Closed true :=
  ⟨lam_closed _ ⟨⟨trivial,trivial⟩,trivial⟩,Machine.tag_closed _⟩

def FiniteFibres (g : Nat → Nat) := ∀ j, ∃ N, ∀ n, g n = j → n < N
def Computes (F : T) (g : Nat → Nat) := ∀ n, Red (F ⬝ num n) (payload (g n))

def track (f : Bool → T) (u : T) : List Bool → T
  | [] => u
  | b :: s => f b ⬝ track f u s

private def counter : E 4 := v 0 ◆ v 3 ◆ v 2 ◆ v 1
private def command : Bool → E 3
  | false => v 2 ◆ v 2 ◆ v 1 ◆ (.lit push ◆ v 0)
  | true => .lit loop ◆ (v 1 ◆ v 0)

private def instr (b : Bool) : E 1 := v 0 ◆ .lit (lam (command b))
def D (b : Bool) := lam (instr b)
private def ready (F : T) (n : Nat) := lam counter ⬝ lam counter ⬝ F ⬝ num n
def seed (F : T) := ready F 0

/-- The evaluator occurs at one fixed position in the initial state. -/
def seedHead := lam counter ⬝ lam counter

theorem seed_shape (F : T) : seed F = seedHead ⬝ F ⬝ num 0 := rfl

theorem seedHead_closed : seedHead.Closed true := by
  have a := lam_closed counter ⟨⟨⟨trivial,trivial⟩,trivial⟩,trivial⟩
  exact ⟨a,a⟩

theorem D_closed (b : Bool) : (D b).Closed true := by
  refine lam_closed (instr b) ⟨trivial,lam_closed (command b) ?_⟩
  cases b
  · exact ⟨⟨⟨trivial,trivial⟩,trivial⟩,push_closed,trivial⟩
  · exact ⟨loop_closed,trivial,trivial⟩

theorem seed_closed {F : T} (c : F.Closed true) : (seed F).Closed true :=
  ⟨⟨seedHead_closed,c⟩,num_closed 0⟩

private theorem runD (b : Bool) (u : T) : Red (D b ⬝ u) (u ⬝ lam (command b)) :=
  fire (instr b) (fun _ => u)

private theorem answer (F : T) (n : Nat) (c : T) :
    Red (ready F n ⬝ c) (c ⬝ lam counter ⬝ F ⬝ num n) :=
  fire counter (x4 (lam counter) F (num n) c)

private theorem count (F : T) (n : Nat) :
    Red (track D (seed F) (List.replicate n false)) (ready F n) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    rw [List.replicate_succ,track]
    refine (ih.right _).trans ((runD false _).trans ((answer F n _).trans ?_))
    rw [ready,← next_num]
    exact fire (command false) (x3 (lam counter) F (num n))

theorem terminal {F : T} {g : Nat → Nat} (h : Computes F g) (n : Nat) :
    Red (track D (seed F) (true :: List.replicate n false)) (loop ⬝ payload (g n)) := by
  rw [track]
  refine ((count F n).right _).trans ((runD true _).trans ((answer F n _).trans ?_))
  exact (fire (command true) (x3 (lam counter) F (num n))).trans ((h n).right loop)

/- The first phase admits a probe that reads the stack back. Two further
   probes distinguish an empty stack and remove one symbol, respectively. -/
private theorem readNum (F : T) (n : Nat) :
    Red (ready F n ⬝ lam (m := 3) (v 0)) (num n) :=
  (answer F n _).trans (fire (v 0) (x3 (lam counter) F (num n)))

private theorem readCons (n : Nat) (u f : T) :
    Red (num (n+1) ⬝ u ⬝ f) (f ⬝ Machine.tag (0 : Machine.Digit) ⬝ num n) := by
  rw [← next_num]
  exact Machine.cons_case u f 0 _

private theorem notEmpty (n : Nat) : ¬ Conv (num 0) (num (n+1)) := by
  intro p
  let f := K ⬝ (K ⬝ S)
  have empty : Red (num 0 ⬝ K ⬝ f) K := Machine.empty_case K f
  have nonempty : Red (num (n+1) ⬝ K ⬝ f) S :=
    (readCons n K f).trans (.cons (.left .k) (.single .k))
  have c := ((p.app (.refl K)).app (.refl f)).trans nonempty.conv
  have clash := (empty.conv.symm.trans c).normal normal_K (payload_normal 0)
  cases clash

private theorem pop (n : Nat) : Red (num (n+1) ⬝ K ⬝ (K ⬝ I)) (num n) :=
  (readCons n K _).trans (.cons (.left .k) (.single (.i rfl)))

private theorem num_unique {i j : Nat} (p : Conv (num i) (num j)) : i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ n => exact (notEmpty n p).elim
  | succ i ih =>
    cases j with
    | zero => exact (notEmpty i p.symm).elim
    | succ j =>
      have c := ((p.app (.refl K)).app (.refl (K ⬝ I))).trans (pop j).conv
      exact congrArg Nat.succ (ih ((pop i).conv.symm.trans c))

private theorem beforeTest (F t : T) : Bdd (fun n => Conv (ready F n) t) := by
  apply Bdd.unique
  intro i j p q
  have c := (p.trans q.symm).app (.refl (lam (m := 3) (v 0)))
  exact num_unique ((readNum F i).conv.symm.trans (c.trans (readNum F j).conv))

/- After a test a dark prefix separates every further argument. At an
   unequal suffix length the first unmatched command would have to be
   convertible to a payload. Each command has an idle partial S head. -/
def checked (j : Nat) : List Bool → T
  | [] => loop ⬝ payload j
  | b :: bs => checked j bs ⬝ lam (command b)

private theorem processed {F : T} {g : Nat → Nat} (h : Computes F g)
    (n : Nat) (bs : List Bool) :
    Red (track D (seed F) (bs ++ true :: List.replicate n false)) (checked (g n) bs) := by
  induction bs with
  | nil => exact terminal h n
  | cons b bs ih =>
    rw [List.cons_append,track,checked]
    exact (runD b _).trans (ih.left _)

private theorem checkedDark (j : Nat) (bs : List Bool) : Shield.Dark (checked j bs) := by
  induction bs with
  | nil => exact loop_dark.app _
  | cons _ _ ih => exact ih.app _

private theorem separate {x y u v : T} (d : Shield.Dark x) (e : Shield.Dark y)
    (p : Conv (x ⬝ u) (y ⬝ v)) : Conv x y ∧ Conv u v := by
  obtain ⟨_,r,s⟩ := p
  obtain ⟨_,_,rfl,a,b⟩ := d.split r
  obtain ⟨_,_,eq,c,f⟩ := e.split s
  cases eq
  exact ⟨⟨_,a,c⟩,⟨_,b,f⟩⟩

private theorem partialHead {a b t : T} (p : Red (S ⬝ a ⬝ b) t) :
    ∃ u v, t = S ⬝ u ⬝ v := by
  generalize eq : S ⬝ a ⬝ b = x at p
  induction p generalizing a b with
  | refl => exact ⟨_,_,eq.symm⟩
  | cons e _ ih =>
    subst_vars
    cases e with
    | left h => cases h with
      | left l => cases l
      | right _ => exact ih rfl
    | right _ => exact ih rfl

private theorem mismatch (j : Nat) (b : Bool) : ¬ Conv (payload j) (lam (command b)) := by
  rintro ⟨_,l,r⟩
  have head : ∃ u v, lam (command b) = S ⬝ u ⬝ v := by
    cases b <;> exact ⟨_,_,rfl⟩
  obtain ⟨u,v,e⟩ := head
  rw [e] at r
  obtain ⟨_,_,shape⟩ := partialHead r
  have clash := ((payload_normal j).red l).trans shape
  cases j <;> cases clash

theorem checked_unique {i j : Nat} {bs cs : List Bool}
    (p : Conv (checked i bs) (checked j cs)) : i = j ∧ bs.length = cs.length := by
  induction bs generalizing cs with
  | nil =>
    cases cs with
    | nil => exact ⟨payload_unique (separate loop_dark loop_dark p).2,rfl⟩
    | cons c cs => exact (mismatch i c (separate loop_dark (checkedDark j cs) p).2).elim
  | cons b bs ih =>
    cases cs with
    | nil => exact (mismatch j b (separate loop_dark (checkedDark i bs) p.symm).2).elim
    | cons _ cs =>
      obtain ⟨v,l⟩ := ih (separate (checkedDark i bs) (checkedDark j cs) p).1
      exact ⟨v,congrArg Nat.succ l⟩

/-- Only rows visible at the given conversion class need finite fibres. -/
def FiniteAt (g : Nat → Nat) (t : T) :=
  ∀ j bs, Conv (checked j bs) t → ∃ N, ∀ n, g n = j → n < N

private theorem afterTest {g : Nat → Nat} {t : T} (f : FiniteAt g t) :
    ∃ N, ∀ n bs, Conv (checked (g n) bs) t → bs.length + (n+1) < N := by
  by_cases e : ∃ i cs, Conv (checked (g i) cs) t
  · obtain ⟨i,cs,c⟩ := e
    obtain ⟨M,h⟩ := f (g i) cs c
    refine ⟨cs.length + (M+1),?_⟩
    intro n bs p
    obtain ⟨v,l⟩ := checked_unique (p.trans c.symm)
    have := h n v
    omega
  · exact ⟨0,fun n bs p => (e ⟨n,bs,p⟩).elim⟩

private theorem words (s : List Bool) :
    (∃ n, s = List.replicate n false) ∨
    (∃ n bs, s = bs ++ true :: List.replicate n false) := by
  induction s with
  | nil => exact .inl ⟨0,rfl⟩
  | cons b s ih =>
    rcases ih with ⟨n,rfl⟩ | ⟨n,bs,rfl⟩
    · cases b with
      | false => exact .inl ⟨n+1,(List.replicate_succ ..).symm⟩
      | true => exact .inr ⟨n,[],rfl⟩
    · exact .inr ⟨n,b::bs,rfl⟩

theorem rare_at {F t : T} {g : Nat → Nat} (h : Computes F g) (f : FiniteAt g t) :
    ∃ N, ∀ s, Conv (track D (seed F) s) t → s.length < N := by
  obtain ⟨A,a⟩ := beforeTest F t
  obtain ⟨B,b⟩ := afterTest f
  refine ⟨max A B,?_⟩
  intro s p
  rcases words s with ⟨n,rfl⟩ | ⟨n,bs,rfl⟩
  · rw [List.length_replicate]
    exact Nat.lt_of_lt_of_le (a n ((count F n).conv.symm.trans p)) (Nat.le_max_left ..)
  · rw [List.length_append,List.length_cons,List.length_replicate]
    exact Nat.lt_of_lt_of_le (b n bs ((processed h n bs).conv.symm.trans p))
      (Nat.le_max_right ..)

/-- Every ordinary conversion class meets only bounded word lengths,
    including words with further instructions after the first test. -/
theorem rare {F : T} {g : Nat → Nat} (h : Computes F g) (f : FiniteFibres g) (t : T) :
    ∃ N, ∀ s, Conv (track D (seed F) s) t → s.length < N :=
  rare_at h fun j _ _ => f j

end Terminal
