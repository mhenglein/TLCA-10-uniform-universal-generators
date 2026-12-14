import HeadBound
import SparseOrbit
import Opaque

/-!
The second list in §31. A term which retains disjoint proper reducts of
all its arguments has enough room for their node counts plus one.
Lists in "stack" are reversed, so the outermost argument comes first.
-/
namespace ParallelInput
open WeakCL T RankProof Interval

def nodes : T → Nat
  | x ⬝ y => nodes x + nodes y + 1
  | _ => 1

theorem positive (t : T) : 0 < nodes t := by
  cases t <;> simp [nodes]

def stack : List T → T → T
  | [], x => x
  | a :: w, x => stack w x ⬝ a

def weight : List T → Nat
  | [] => 0
  | a :: w => weight w + nodes a

variable {b c n : Nat} {a u v x y z f t : T} {as us vs : List T}

theorem children (m : x ⬝ y ∈ pool b) : x ∈ pool b ∧ y ∈ pool b := by
  induction b with
  | zero => simp [pool] at m
  | succ b ih =>
    have g : pool b ⊆ pool (b+1) := pool_mono (Nat.le_succ b)
    rcases List.mem_append.mp m with l | r
    · exact ⟨g (ih l).1,g (ih l).2⟩
    rcases List.mem_cons.mp r with k | r
    · cases k
    obtain ⟨p,h,q⟩ := List.mem_flatMap.mp r
    obtain ⟨s,d,e⟩ := List.mem_map.mp q
    cases e
    exact ⟨g h,g d⟩

/-- One ordinary reduction per argument. -/
inductive Paths : List T → List T → Prop where
  | nil : Paths [] []
  | cons {x y : T} {xs ys : List T} : Red x y → Paths xs ys → Paths (x :: xs) (y :: ys)

/-- The numerical consequence of retaining disjoint proper subtrees
that is used in the proof. The output pool cannot depend on the inputs. -/
def Retains (f : T) :=
  ∀ {w : List T} {t : T} {b : Nat}, Red (stack w f) t → t ∈ pool b →
    ∃ vs, Paths w vs ∧ (∀ v ∈ vs, v ∈ pool b) ∧ weight vs < nodes t

theorem dark_stack (h : Shield.Dark f) (w : List T) : Shield.Dark (stack w f) := by
  induction w with
  | nil => exact h
  | cons a _ ih => exact ih.app a

theorem dark_retains (h : Shield.Dark f) : Retains f := by
  intro w t b r m
  induction w generalizing t with
  | nil => exact ⟨[],.nil,by simp,positive t⟩
  | cons a w ih =>
    obtain ⟨_,v,rfl,s,p⟩ := (dark_stack h w).split r
    obtain ⟨vs,g,d,e⟩ := ih s (children m).1
    refine ⟨v :: vs,.cons p g,?_,?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with eq | l
      · subst u; exact (children m).2
      · exact d _ l
    · simp only [weight,nodes]
      omega

/-- Replace individual occurrences of f by arbitrary members of pool b. -/
inductive Pair (f : T) (b : Nat) : T → T → Prop where
  | tag {a : T} : a ∈ pool b → Pair f b f a
  | k : Pair f b K K
  | s : Pair f b S S
  | id : Pair f b T.I T.I
  | name {j} : Pair f b (.var j) (.var j)
  | app {x y a c : T} : Pair f b x y → Pair f b a c → Pair f b (x ⬝ a) (y ⬝ c)

theorem Pair.same (f : T) (b : Nat) (x : T) : Pair f b x x := by
  induction x with
  | K => exact .k
  | S => exact .s
  | I => exact .id
  | var => exact .name
  | app _ _ l r => exact .app l r

inductive Pairs (f : T) (b : Nat) : List T → List T → Prop where
  | nil : Pairs f b [] []
  | cons {x y : T} {xs ys : List T} : Pair f b x y → Pairs f b xs ys → Pairs f b (x :: xs) (y :: ys)

def Mark (f : T) (b : Nat) (x y : T) :=
  ∃ a ∈ pool b, ∃ us vs, x = stack us f ∧ y = stack vs a ∧ Pairs f b us vs

theorem mark (m : a ∈ pool b) : Mark f b f a :=
  ⟨_,m,[],[],rfl,rfl,.nil⟩

theorem Mark.more (p : Mark f b x y) (g : Pair f b u v) : Mark f b (x ⬝ u) (y ⬝ v) := by
  obtain ⟨_,m,us,vs,rfl,rfl,q⟩ := p
  exact ⟨_,m,u :: us,v :: vs,rfl,rfl,.cons g q⟩

/-- A concrete head step either starts inside a marked function prefix
or has exactly the same symbolic step. -/
theorem Pair.head (p : Pair f b x y) (e : Head x t) :
    Mark f b x y ∨ ∃ z, Step true y z ∧ Pair f b t z := by
  induction e generalizing y with
  | left _ ih =>
    cases p with
    | tag m => exact .inl (mark m)
    | app l r =>
      rcases ih l with q | ⟨_,s,g⟩
      · exact .inl (q.more r)
      · exact .inr ⟨_,.left s,.app g r⟩
  | i =>
    cases p with
    | tag m => exact .inl (mark m)
    | app h a =>
      cases h with
      | tag m => exact .inl ((mark m).more a)
      | id => exact .inr ⟨_,.i rfl,a⟩
  | k =>
    cases p with
    | tag m => exact .inl (mark m)
    | app h a =>
      cases h with
      | tag m => exact .inl ((mark m).more a)
      | app j l =>
        cases j with
        | tag m => exact .inl (((mark m).more l).more a)
        | k => exact .inr ⟨_,.k,l⟩
  | s =>
    cases p with
    | tag m => exact .inl (mark m)
    | app h a =>
      cases h with
      | tag m => exact .inl ((mark m).more a)
      | app j r =>
        cases j with
        | tag m => exact .inl (((mark m).more r).more a)
        | app g l =>
          cases g with
          | tag m => exact .inl ((((mark m).more l).more r).more a)
          | s => exact .inr ⟨_,.s,.app (.app l a) (.app r a)⟩

end ParallelInput
