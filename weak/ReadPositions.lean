import ReadFresh
import ReadCut

/-! One-based input positions in §30. V, G and E are sets written as
predicates. Supply in V can avoid any finite set of names. -/
namespace Reading
open WeakCL T

def word (p : T) : Nat → T
  | 0 => p
  | n+1 => word p n ⬝ .var (n+1)

def V (n : Nat) (x : T) (i : Nat) :=
  0 < i ∧ i ≤ n ∧ ∀ m, n ≤ m → Fresh i m x

inductive MaxCall (w : T) : T → Prop where
  | root : Call w → MaxCall w w
  | left {a b} : ¬ Call (a ⬝ b) → MaxCall w a → MaxCall w (a ⬝ b)
  | right {a b} : ¬ Call (a ⬝ b) → MaxCall w b → MaxCall w (a ⬝ b)

def G (n : Nat) (u : T) (i : Nat) := ∃ w, MaxCall w u ∧ V n w i

def E (p : T) (n i : Nat) := ∀ u, Red (word p n) u → G n u i

/-- Forget all costs and head restrictions on selecting a subtree.
Every input supplied after the word is outside its numbered positions. -/
inductive View (n : Nat) : T → T → Prop where
  | start {x} : View n x x
  | path {x y z} : View n x y → Red y z → View n x z
  | supply {x y k} : View n x y → n < k → View n x (y ⬝ .var k)
  | left {x a b} : View n x (a ⬝ b) → View n x a
  | right {x a b} : View n x (a ⬝ b) → View n x b

variable {p x t w u a : T} {i j n r : Nat}

theorem v_iff : V n x i ↔ 0 < i ∧ i ≤ n ∧ Reads i x := by
  refine ⟨fun ⟨l,h,f⟩ => ⟨l,h,(fresh_iff h).mp (f n (Nat.le_refl n))⟩,?_⟩
  exact fun ⟨l,h,f⟩ => ⟨l,h,fun _ e => (fresh_iff (Nat.le_trans h e)).mpr f⟩

theorem visible_iff : Visible i u ↔ ∃ w, MaxCall w u ∧ Reads i w := by
  constructor
  · intro p
    induction p with
    | here e f => exact ⟨_,.root e,f⟩
    | left e _ ih =>
      obtain ⟨_,g,h⟩ := ih
      exact ⟨_,.left e g,h⟩
    | right e _ ih =>
      obtain ⟨_,g,h⟩ := ih
      exact ⟨_,.right e g,h⟩
  · rintro ⟨_,p,r⟩
    induction p with
    | root e => exact .here e r
    | left e _ ih => exact .left e ih
    | right e _ ih => exact .right e ih

theorem g_iff : G n u i ↔ 0 < i ∧ i ≤ n ∧ Visible i u := by
  constructor
  · rintro ⟨_,p,q⟩
    obtain ⟨l,h,r⟩ := v_iff.mp q
    exact ⟨l,h,visible_iff.mpr ⟨_,p,r⟩⟩
  · rintro ⟨l,h,e⟩
    obtain ⟨_,p,r⟩ := visible_iff.mp e
    exact ⟨_,p,v_iff.mpr ⟨l,h,r⟩⟩

theorem View.select (q : View n x t) (o : Operand a t) : View n x a := by
  induction o with
  | last => exact .right q
  | prev _ ih => exact ih (.left q)

theorem View.inspect (q : View n x t) (l : i ≤ n) (h : j ≤ n) : Inspect i j x t := by
  induction q with
  | start => exact .start
  | path _ e ih => exact .path ih e
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih
  | supply _ e ih =>
    exact .supply ih (Nat.ne_of_gt (Nat.lt_of_le_of_lt l e))
      (Nat.ne_of_gt (Nat.lt_of_le_of_lt h e))

theorem word_avoid (c : p.Closed true) (h : r < j) : Avoid j (word p r) := by
  induction r with
  | zero =>
    change Avoid j p
    induction p with
    | app _ _ l r => exact ⟨l c.1,r c.2⟩
    | var => exact False.elim c
    | _ => trivial
  | succ _ ih =>
    exact ⟨ih (Nat.lt_trans (Nat.lt_succ_self _) h),Nat.ne_of_lt h⟩

theorem word_suffix (p : T) (l : i ≤ r) (h : r ≤ n) :
    ∃ tail : List T, word p n = tail.foldl T.app (word p r) ∧ ∀ a ∈ tail, Avoid i a := by
  induction h with
  | refl => exact ⟨[],rfl,by simp⟩
  | @step k hk ih =>
    obtain ⟨tail,e,f⟩ := ih
    refine ⟨tail ++ [.var (k+1)],by simp [word,e],?_⟩
    intro a g
    rcases List.mem_append.mp g with g | g
    · exact f a g
    · cases List.mem_singleton.mp g
      exact Nat.ne_of_gt (Nat.lt_succ_of_le (Nat.le_trans l hk))

/-- Lemma 30.2, including observations after any number of selections. -/
theorem atCut (c : p.Closed true) (q : View n (word p n) t)
    (a : V n t i) (b : V n t j) (l : i ≤ r) (h : r < j) : E p r i := by
  obtain ⟨li,hi,s⟩ := v_iff.mp a
  obtain ⟨_,hj,d⟩ := v_iff.mp b
  obtain ⟨tail,e,f⟩ := word_suffix p l (Nat.le_trans (Nat.le_of_lt h) hj)
  have v := q.inspect hi hj
  rw [e] at v
  exact fun _ z => g_iff.mpr ⟨li,l,cut (word_avoid c h) f v s d z⟩

/-- Once the pair language supplies the two loops of Theorem 30.1,
each first mark survives all later prefixes. This does not assume
compatible witnesses across lengths. -/
theorem progression {d e : Nat} (c : p.Closed true) (pos : 0 < e)
    (pairs : ∀ h k : Nat, ∃ t, View (n+h*d+k*e) (word p (n+h*d+k*e)) t ∧
      V (n+h*d+k*e) t (i+h*d) ∧ V (n+h*d+k*e) t (j+h*d+k*e)) :
    ∀ h r, i+h*d ≤ r → E p r (i+h*d) := by
  intro h r l
  obtain ⟨_,q,a,b⟩ := pairs h (r+1)
  have big := Nat.le_mul_of_pos_right (r+1) pos
  exact atCut c q a b l (by omega)

namespace Indexed

/-- Identity exposes all inputs at once. -/
theorem identityWord (n : Nat) :
    ∃ w, Red (word I (n+1)) w ∧ tip w = .var 1 ∧
      ∀ i, 0 < i → i ≤ n+1 → i = 1 ∨ Operand (.var i) w := by
  induction n with
  | zero =>
    refine ⟨.var 1,.single (.i rfl),rfl,fun i l h => .inl (by omega)⟩
  | succ n ih =>
    obtain ⟨w,g,p,f⟩ := ih
    refine ⟨w ⬝ .var (n+2),g.left _,p,?_⟩
    intro i l h
    by_cases e : i = n+2
    · subst i; exact .inr .last
    · exact (f i l (by omega)).imp_right Operand.prev

theorem identityAll (l : 0 < i) (h : i ≤ r) : E I r i := by
  obtain ⟨w,g,p,f⟩ := identityWord r
  have v (k : Nat) (a : 0 < k) (b : k ≤ r+1) : V (r+1) w k := by
    refine v_iff.mpr ⟨a,b,?_⟩
    rcases f k a b with e | o
    · subst k; exact .hit p
    · exact .select ⟨_,p⟩ o (.hit rfl)
  exact atCut rfl (.path .start g) (v i l (Nat.le.step h))
    (v (r+1) (by omega) (by omega)) h (by omega)

/-- The first input to K I is lost even when later inputs are present. -/
theorem erased : ¬ E (K ⬝ I) 1 1 := by
  intro e
  exact covered_iff.mp Covered.id (g_iff.mp (e I (.single .k))).2.2

theorem erasedPair (l : 1 < j) (q : View n (word (K ⬝ I) n) t)
    (a : V n t 1) (b : V n t j) : False :=
  erased (atCut ⟨trivial,rfl⟩ q a b (Nat.le_refl 1) l)

end Indexed

end Reading
