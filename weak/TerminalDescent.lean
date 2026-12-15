import TerminalExit
import TerminalMarker
import UnaryChoice

/-! A single bound is chosen before all visits to a record. The bound
    changes only on descent through an edge of the fixed context. -/
namespace Terminal
open WeakCL T
open Interval (Source AllSlots)
open RankProof (pool covered)
open Presentation.Choice Four

variable {p : Plan} {y : T} {b : Nat}

private def Reaches (p : Plan) (b : Nat) (t : T) :=
  ∃ x y, Dec p (Source b) x y ∧ Source b y ∧ Walk p x t

private theorem getSlots (h : AllSlots b y) : Slots (Source b) y := by
  induction y with
  | app _ _ ih _ => exact ⟨ih h.2.1,h.2.2⟩
  | _ => trivial

/-- The marker is collapsed on a separate path. This estimate applies at
    any boundary, regardless of the predicate on stored projections. -/
private theorem uniformSlots (sim : Simulation p) (C : Ctx) (b : Nat) :
    ∃ j, b ≤ j ∧ ∀ {P : T → Prop} {n : Nat} {x y : T},
      Source b y → Dec p P x y → Walk p x (C.plug (marker n)) → AllSlots j y := by
  obtain ⟨e,out⟩ := exits sim (C.plug K)
  obtain ⟨k,slots⟩ := Interval.Whole.root (max b e)
  refine ⟨max b k,Nat.le_max_left ..,?_⟩
  intro P n x y src d w
  have drop : Red (marker n) K := .single .k
  have exit := out d (w.trans (Inert.ordinary (drop.plug C)))
  exact (slots _ (src.mono (Nat.le_max_left ..))
    (exit.mono (Nat.le_max_right ..))).mono (Nat.le_max_right ..)

/-- Structural splitting uses the current bound. At an interrupted call
    first bound the length of the visible word and expand only that frame. -/
private theorem cuts (sim : Simulation p) (C : Ctx) (h : LocalBound p (C.plug K)) (b : Nat) :
    ∃ k, ∀ (n : Nat) (u v : T), C.plug (marker n) = u ⬝ v →
      Reaches p b (C.plug (marker n)) →
      ∃ z, Source k z ∧ Cut p (Source k) z (u ⬝ v) := by
  obtain ⟨j,le,slots⟩ := uniformSlots sim C b
  obtain ⟨m,small⟩ := visible_local C h
  obtain ⟨k,expand⟩ := expansion_bound p j m
  refine ⟨max j k,?_⟩
  rintro n u v eq ⟨x,y,d,src,w⟩
  have ok : Allowed p (Source j) y (C.plug (marker n)) :=
    fun _ _ r d' w' => getSlots (slots (src.red r) d' w')
  have k0 : Source j K := (Source.ofMem (b := 0) (by simp [pool])).mono (Nat.zero_le _)
  obtain ⟨a,z,r,f⟩ := sim (Source j) k0 (d.mono (fun _ s => s.mono le)) w ok
  have dz := src.red r
  have advance : ∀ t, Source j t → Source (max j k) t :=
    fun _ s => s.mono (Nat.le_max_left ..)
  rw [eq] at f
  cases f with
  | app f d' w' =>
    exact ⟨_,advance _ (dz.mono le),.app .refl (f.info.1.mono advance)
      (d'.mono advance) f.info.2 w'⟩
  | stop _ _ _ vis ex =>
    rw [← eq] at vis
    obtain ⟨_,s,c⟩ := expand _ _ (small n _ vis) ex
    cases c with
    | app e l r wl wr =>
      exact ⟨_,s.mono (Nat.le_max_right ..),.app e (l.mono advance) (r.mono advance) wl wr⟩

/-- An expanded frame need not be a projected reduct of the entering term.
    It has its own uniform source bound. At its split the actual components
    still reach the two children, so the same fixed exit estimate applies. -/
private theorem descend (sim : Simulation p) (C : Ctx) (h : LocalBound p (C.plug K)) (b : Nat) :
    ∃ j, ∀ (n : Nat) (u v : T), C.plug (marker n) = u ⬝ v →
      Reaches p b (C.plug (marker n)) → Reaches p j u ∧ Reaches p j v := by
  obtain ⟨k,split⟩ := cuts sim C h b
  obtain ⟨j,le,slots⟩ := uniformSlots sim C k
  refine ⟨j,?_⟩
  intro n u v eq g
  obtain ⟨_,src,c⟩ := split n u v eq g
  cases c with
  | app r l a wl wa =>
    have w := walkApp wl wa
    rw [← eq] at w
    have all := slots (src.red r) (.app l a) w
    exact ⟨⟨_,_,l.mono (fun _ s => s.mono le),all.2.1.top,wl⟩,
      ⟨_,_,a.mono (fun _ s => s.mono le),all.2.2,wa⟩⟩

private theorem payloadBound (b : Nat) : Bdd (fun n => Source b (payload n)) := by
  have lim : Bdd (fun n => Represented (pool b) (payload n)) :=
    Bdd.list (p := fun a i => Conv (payload i) a)
      (fun _ _ => Bdd.unique fun _ _ f g => payload_unique (f.trans g.symm))
  exact lim.mono fun _ s => s.rep

/-- The final bound is uniform in every actual source whose projection
    and stored inputs meet the entering bound. -/
private theorem marker_bound (sim : Simulation p) (C : Ctx) (h : LocalBound p (C.plug K)) (b : Nat) :
    Bdd (fun n => Reaches p b (C.plug (marker n))) := by
  induction C generalizing b with
  | hole =>
    obtain ⟨j,next⟩ := descend sim .hole h b
    refine (payloadBound j).mono ?_
    intro n g
    obtain ⟨_,_,d,s,w⟩ := (next n (K ⬝ K) (payload n) rfl g).2
    exact s.red (literal sim d w (.inr ⟨n,rfl⟩))
  | left C a ih =>
    obtain ⟨j,next⟩ := descend sim (.left C a) h b
    exact (ih h.left j).mono fun n g => (next n _ a rfl g).1
  | right a C ih =>
    obtain ⟨j,next⟩ := descend sim (.right a C) h b
    exact (ih h.right j).mono fun n g => (next n a _ rfl g).2

/-- No fixed open or closed source can realize arbitrarily many markers
    in one fixed context, even allowing choices before and after copying. -/
theorem finite_markers_at (sim : Simulation p) (x : T) (C : Ctx) (h : LocalBound p (C.plug K)) :
    Bdd (fun n => Walk p x (C.plug (marker n))) := by
  obtain ⟨y,d⟩ := Dec.plain p (Source 0) x
  obtain ⟨b,m⟩ := covered y
  exact (marker_bound sim C h b).mono fun _ w =>
    ⟨_,_,d.mono (fun _ s => s.mono (Nat.zero_le _)),Source.ofMem m,w⟩

theorem finite_markers (sim : Simulation p) (h : Rare p) (x : T) (C : Ctx) :
    Bdd (fun n => Walk p x (C.plug (marker n))) :=
  finite_markers_at sim x C fun u _ => length_bound h u

/-- A successful pattern must carry unbounded observations at a subtree
    of its own collapse. The source does not enter this finite set. -/
theorem not_local (sim : Simulation p) {x : Presentation.Term 4} {q : Presentation.Pattern 4}
    (u : 0 < holes q) (g : ∀ t : Presentation.Term 4, t.Closed → Path (gate (program p)) x (q.fill t)) :
    ¬ LocalBound p (atK q) := by
  intro h
  obtain ⟨C,e,f⟩ := oneMarkerAtK (choices p) q ((uses q).mpr u)
  rw [← e] at h
  have pure : ∀ d ∈ choices p, d.Closed true := by
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact first_closed p
    · cases List.mem_singleton.mp hd
      exact second_closed p
  obtain ⟨N,bound⟩ := finite_markers_at sim (view x) C h
  have w := (viewPath pure (g _ (put_closed (marker N)))).trans (f N)
  exact Nat.lt_irrefl N (bound N w)

private theorem nullary (sim : Simulation p) (h : Rare p) (one : Bool) :
    ¬ Admits (gate (program p)) one := by
  rintro ⟨x,q,u,_,g⟩
  exact not_local sim u g fun t _ => length_bound h t

theorem excludes (sim : Simulation p) (h : Rare p) (one : Bool) :
    (¬ Admits (Unary.system (program p)) one) ∧ (¬ Admits (gate (program p)) one) :=
  ⟨fun g => nullary sim h one (Unary.included g),nullary sim h one⟩

end Terminal
