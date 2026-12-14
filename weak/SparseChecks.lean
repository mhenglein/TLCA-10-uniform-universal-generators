import SparseWord
import Register

/-! The concrete reset, reducible letters, and two lost hypotheses. -/
namespace Interval.Sparse
open WeakCL T RankProof Presentation Presentation.Choice
open Machine (E v lam fire x2 x3)

theorem literal (p : T) (b j : Nat) (exits : List T) :
    ∃ n, ∀ xs : List T, Few Register.B j xs → (∀ a ∈ xs, Source b a) →
      ∀ e ∈ exits, Red (xs.foldl T.app p) e → Source n (xs.foldl T.app p) := by
  obtain ⟨c,u⟩ := Whole.uniform exits (fun x i => x ∈ pool i)
    (fun _ _ _ l d => pool_mono l d) covered
  obtain ⟨n,h⟩ := sparse (r := Register.B) Register.reset p (max b c) j
  exact ⟨n,fun xs k d e m => h xs k (fun a g => (d a g).mono (Nat.le_max_left ..))
    [] e (pool_mono (Nat.le_max_right ..) (u e m))⟩

theorem many {a : T} (c : Conv a Register.B) (n : Nat) : Few Register.B 0 (List.replicate n a) := by
  induction n with
  | zero => exact .nil
  | succ n ih => rw [List.replicate_succ]; exact .keep c ih

/-- Arbitrary length with no exceptional inputs, followed by any word. -/
theorem sample (n : Nat) (ys : List T) :
    Few Register.B 0 (List.replicate n (Register.B ⬝ S)) ∧
    Red (ys.foldl T.app ((List.replicate n (Register.B ⬝ S)).foldl T.app Register.B)) Register.B := by
  have loop (xs : List T) : Red (xs.foldl T.app Register.B) Register.B := by
    induction xs with
    | nil => exact .refl
    | cons a xs ih => exact (Silent.liftArgs (Register.reset a) xs).trans ih
  exact ⟨many (Register.reset S).conv n,
    (Silent.liftArgs (loop _) ys).trans (loop ys)⟩

/- Dropping the bound on exceptions. An instruction either pushes K
    on the right-nested payload, returns it, or discards it. -/
namespace Counter

def body : E 3 := v 0 ◆ v 2 ◆ v 1
def state (q : T) := lam body ⬝ lam body ⬝ q
def advance : E 2 := v 1 ◆ v 1 ◆ (.lit K ◆ v 0)
def read : E 2 := v 0
def stop : E 2 := .lit T.I

theorem feed (q a : T) : Red (state q ⬝ a) (a ⬝ lam body ⬝ q) :=
  fire body (x3 (lam body) q a)

def word (n : Nat) := (List.replicate n (lam advance)).foldl T.app (state S)

theorem build (n : Nat) : Red (word n) (state (payload n)) := by
  induction n with
  | zero => exact .refl
  | succ n ih =>
    have eq : word (n+1) = word n ⬝ lam advance := by
      simp only [word,List.replicate_succ',List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [eq]
    exact (ih.left _).trans ((feed _ _).trans (fire advance (x2 (lam body) (payload n))))

theorem twoReads (n : Nat) :
    Red (word n ⬝ lam stop) T.I ∧ Red (word n ⬝ lam read) (payload n) := by
  have h (a) := ((build n).left a).trans (feed _ a)
  exact ⟨(h _).trans (fire stop (x2 (lam body) (payload n))),
    (h _).trans (fire read (x2 (lam body) (payload n)))⟩

theorem active :
    (∀ n, Red (word n ⬝ lam stop) T.I) ∧ ¬ ∃ b, ∀ n, Source b (word n) := by
  refine ⟨fun n => (twoReads n).1,?_⟩
  rintro ⟨b,h⟩
  obtain ⟨i,m⟩ := covered (lam read)
  apply no_finite_payload_cover
  refine ⟨pool (max b i+1),fun n => ?_⟩
  have f := (h n).mono (Nat.le_max_left b i)
  have g := Source.ofMem (pool_mono (Nat.le_max_right b i) m)
  exact ((f.app g).red (twoReads n).2).rep

end Counter

/-- Even reset-only spines may have distinct classes without the exit.
    Every reduct of an open variable spine retains its exact length. -/
private def lengthAtVar : T → Option Nat
  | .var _ => some 0
  | .app t _ => (lengthAtVar t).map Nat.succ
  | _ => none

private theorem keepLength {x y : T} {n : Nat} (s : WeakCL.Step true x y)
    (d : lengthAtVar x = some n) : lengthAtVar y = some n := by
  induction s generalizing n with
  | i | k | s => simp [lengthAtVar] at d
  | right => exact d
  | @left u v a _ keep =>
    simp only [lengthAtVar] at d ⊢
    cases h : lengthAtVar u with
    | none => simp [h] at d
    | some m => rw [keep h]; rw [h] at d; exact d

private theorem fixed {x y : T} {n : Nat} (e : Red x y) (d : lengthAtVar x = some n) :
    lengthAtVar y = some n := by
  induction e with
  | refl => exact d
  | cons s _ ih => exact ih (keepLength s d)

theorem noExit : ¬ ∃ b, ∀ n, Source b (orbit Register.B (.var 0) n) := by
  have len (n : Nat) : lengthAtVar (orbit Register.B (.var 0) n) = some n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [orbit,lengthAtVar,ih]
  have unique {i j} (g : Conv (orbit Register.B (.var 0) i) (orbit Register.B (.var 0) j)) : i = j := by
    obtain ⟨_,d,e⟩ := g
    exact Option.some.inj ((fixed d (len i)).symm.trans (fixed e (len j)))
  rintro ⟨b,h⟩
  obtain ⟨n,m⟩ := Bdd.list (l := pool b)
    (p := fun t i => Conv (orbit Register.B (.var 0) i) t)
    (fun _ _ => Bdd.unique fun _ _ e g => unique (e.trans g.symm))
  exact Nat.lt_irrefl n (m n (h n).rep)

end Interval.Sparse
