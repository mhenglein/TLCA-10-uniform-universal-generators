import TerminalFinish
import SpineSource

/-! The stop may see a subtree of the marker, a fixed part of the context,
    or the whole marker in an application. Bound command length first.
    Only then expand the raw templates on the saved inputs. -/
namespace Terminal
open WeakCL T
open Interval (Source)

variable {p : Plan} {s : List Bool} {x y : T}

private theorem shows_red (g : Shows p s x) (r : Red x y) : Shows p s y := by
  obtain ⟨a,q,z,l,h | h⟩ := g
  · exact ⟨a,q,z,l,.inl (h.trans (Inert.ordinary r))⟩
  · exact ⟨a,q,z,l,.inr (h.trans (Inert.ordinary r))⟩

/-- Finiteness is needed only at the subtrees of the collapsed pattern. -/
def LocalBound (p : Plan) (t : T) :=
  ∀ u, Inside u t → ∃ m, ∀ s, Shows p s u → s.length < m

theorem LocalBound.left (h : LocalBound p (x ⬝ y)) : LocalBound p x :=
  fun u i => h u (.left i)

theorem LocalBound.right (h : LocalBound p (x ⬝ y)) : LocalBound p y :=
  fun u i => h u (.right i)

private def Limited (p : Plan) (f : Nat → T) :=
  ∃ m, ∀ n u s, Inside u (f n) → Shows p s u → s.length < m

private theorem joinLimit {f g : Nat → T} (a : Limited p f) (b : Limited p g)
    {x y : T} (h : LocalBound p (x ⬝ y)) (r : ∀ n, Red (f n ⬝ g n) (x ⬝ y)) :
    Limited p (fun n => f n ⬝ g n) := by
  obtain ⟨u,l⟩ := a
  obtain ⟨v,k⟩ := b
  obtain ⟨w,c⟩ := h _ .here
  refine ⟨max w (max u v),?_⟩
  intro n z s m d
  cases m with
  | here => exact Nat.lt_of_lt_of_le (c _ (shows_red d (r n))) (Nat.le_max_left ..)
  | left i => exact Nat.lt_of_lt_of_le (l n _ _ i d) (by omega)
  | right i => exact Nat.lt_of_lt_of_le (k n _ _ i d) (by omega)

private theorem fixedLimit (t : T) (h : LocalBound p t) : Limited p (fun _ => t) := by
  have atom (z : T) (a : LocalBound p z) (e : ∀ u, Inside u z → u = z) :
      Limited p (fun _ => z) := by
    obtain ⟨m,k⟩ := a _ .here
    refine ⟨m,?_⟩
    intro _ u s i d
    rw [e u i] at d
    exact k _ d
  induction t with
  | app x y l r => exact joinLimit (l h.left) (r h.right) h (fun _ => .refl)
  | _ => exact atom _ h (by intro u i; cases i; rfl)

private theorem inChain {u : T} (n : Nat) (i : Inside u (payload n)) : Link u := by
  induction n with
  | zero =>
    change Inside u S at i
    cases i
    exact .inr ⟨0,rfl⟩
  | succ n ih =>
    change Inside u (K ⬝ payload n) at i
    cases i with
    | here => exact .inr ⟨n+1,rfl⟩
    | left l => cases l; exact .inl rfl
    | right r => exact ih r

private theorem contextLimit (C : Ctx) (h : LocalBound p (C.plug K)) :
    Limited p (fun n => C.plug (marker n)) := by
  have drop (n : Nat) : Red (marker n) K := .single .k
  induction C with
  | hole =>
    obtain ⟨m,b⟩ := h _ .here
    refine ⟨m,?_⟩
    intro n u s i d
    change Inside u (K ⬝ K ⬝ payload n) at i
    cases i with
    | here => exact b s (shows_red d (drop n))
    | right r => exact (no_link d (inChain n r)).elim
    | left l =>
      cases l with
      | here => exact (no_partial_K d).elim
      | left j | right j => cases j; exact (no_link d (.inl rfl)).elim
  | left C a ih =>
    exact joinLimit (ih h.left) (fixedLimit a h.right) h (fun n => ((drop n).plug C).left a)
  | right a C ih =>
    exact joinLimit (fixedLimit a h.left) (ih h.right) h (fun n => ((drop n).plug C).right a)

/-- A stop may expose the current state or the second child.
    The bound precedes the marker index and every history. -/
theorem visible_local (C : Ctx) (h : LocalBound p (C.plug K)) :
    ∃ m, ∀ (n : Nat) (s : List Bool), Visible p s (C.plug (marker n)) → s.length < m := by
  obtain ⟨m,b⟩ := contextLimit C h
  refine ⟨m,?_⟩
  rintro n s ⟨u,i,g | g⟩
  · exact b n u s i g
  · exact Nat.lt_trans (Nat.lt_succ_self _) (b n u _ i g)

theorem visible_bound (h : Rare p) (C : Ctx) :
    ∃ m, ∀ (n : Nat) (s : List Bool), Visible p s (C.plug (marker n)) → s.length < m :=
  visible_local C fun u _ => length_bound h u

private def words : Nat → List (List Bool)
  | 0 => []
  | n+1 => [] :: ((words n).map (false :: ·) ++ (words n).map (true :: ·))

private theorem short_word {n : Nat} (h : s.length < n) : s ∈ words n := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    cases s with
    | nil => exact .head _
    | cons b s =>
      have a := ih (s := s) (Nat.lt_of_succ_lt_succ h)
      apply List.mem_cons_of_mem
      cases b
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨s,a,rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨s,a,rfl⟩)

private def Fits (b : Nat) (t : T) (j : Nat) :=
  ∀ σ : Nat → T, (∀ i, Source b (σ i)) → Source j (sub σ t)

private theorem templateBound (b : Nat) (t : T) : ∃ j, Fits b t j := by
  induction t with
  | var i => exact ⟨b,fun _ g => g i⟩
  | app _ _ f a =>
    obtain ⟨j,g⟩ := f
    obtain ⟨k,h⟩ := a
    exact ⟨max j k + 1, fun σ d =>
      ((g σ d).mono (Nat.le_max_left j k)).app ((h σ d).mono (Nat.le_max_right j k))⟩
  | _ => exact ⟨0,fun _ _ => Interval.Source.ofMem (by simp [sub,RankProof.pool])⟩

/-- There are finitely many binary command words below the length bound.
    Each raw term is a fixed template, followed by at most two inputs.
    The resulting budget also covers their arbitrary substitutions. -/
theorem expansion_bound (p : Plan) (b m : Nat) :
    ∃ j, ∀ (s : List Bool) (t : T), s.length < m → Expanded p (Source b) s t →
      ∃ z, Source j z ∧ Cut p (Source b) z t := by
  obtain ⟨n,fit⟩ := Interval.Whole.uniform (words m) (fun u => Fits b (raw p u).term)
    (fun _ _ _ l f σ h => (f σ h).mono l) (fun _ => templateBound b _)
  refine ⟨max n b + 2,?_⟩
  rintro s t l ⟨σ,a,d,r,u,v,c⟩
  have g := (fit s (short_word l) σ r).mono (Nat.le_max_left n b)
  have k := g.app (u.mono (Nat.le_max_right n b))
  rcases c with c | c | c
  · exact ⟨_,g.mono (by omega),c⟩
  · exact ⟨_,k.mono (by omega),c⟩
  · exact ⟨_,k.app (v.mono (by omega)),c⟩

end Terminal
