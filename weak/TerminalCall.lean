import TerminalFlight

/-! The complete list of possible interruptions of a public call.
    The head steps act on literal unreduced operands. -/
namespace Terminal
open WeakCL T

inductive Pause (u c r : T) : T → Prop
  | early {a} : Heads u a → Pause u c r (a ⬝ c)
  | middle {a} : Pause u c r (a ⬝ c ⬝ r)
  | late {a b} : Pause u c r (a ⬝ c ⬝ b ⬝ r)

variable {p : Plan} {P : T → Prop} {n : Nat} {s : List Bool}
  {u v x y a b c t z : T} {ρ σ : Nat → T} {w : Stack p P}

theorem Pause.app (h : Pause u c z t) : ∃ l r, t = l ⬝ r := by
  cases h <;> exact ⟨_,_,rfl⟩

/-- On completion the length strictly decreases. At every earlier
    stop there is still a separate occurrence of c on the spine. -/
theorem segment (A : Answer p s u) (ρ : Nat → T) (c : T) (w : Stack p P)
    (f : Flight p n (loopA w (sub ρ (u ⬝ c))) t) :
    (∃ m, m < n ∧ Flight p m (loopA w (sub ρ (c ⬝ (A.f ⬝ c) ⬝ (A.b ⬝ c)))) t) ∨
    ∃ z, Heads (u ⬝ c) z ∧ Pause u c (A.b ⬝ c) z ∧ Along p (loopA w (sub ρ z)) t := by
  rcases race (F := fun v => loopA w (v ⬝ sub ρ c)) ρ
    (fun _ _ h => stackHead w (.left h)) A.enter f with ⟨n₀,l₀,f₀⟩|⟨_,_,r,g⟩
  · have r₀ := heads_left A.enter c
    cases f₀ with
    | stop g => exact .inr ⟨_,r₀,.early A.enter,g⟩
    | more e₀ g₀ =>
      cases e₀.det (stackHead w (sub_head ρ (Head.s (a := A.a) (b := A.b) (c := c))))
      have r₁ : Heads (u ⬝ c) (A.a ⬝ c ⬝ (A.b ⬝ c)) := r₀.trans (.single .s)
      rcases race (F := fun v => loopA w (v ⬝ sub ρ c ⬝ sub ρ (A.b ⬝ c))) ρ
        (fun _ _ h => stackHead w (.left (.left h))) A.next g₀
        with ⟨n₁,l₁,f₁⟩|⟨_,_,r,g⟩
      · have r₂ := r₁.trans (heads_left (heads_left A.next c) (A.b ⬝ c))
        cases f₁ with
        | stop g => exact .inr ⟨_,r₂,.middle,g⟩
        | more e₁ g₁ =>
          have step₁ := Head.left (c := A.b ⬝ c) (Head.s (a := A.e) (b := A.f) (c := c))
          cases e₁.det (stackHead w (sub_head ρ step₁))
          have r₃ := r₂.trans (.single step₁)
          rcases race (F := fun v => loopA w (v ⬝ sub ρ c ⬝ sub ρ (A.f ⬝ c) ⬝ sub ρ (A.b ⬝ c))) ρ
            (fun _ _ h => stackHead w (.left (.left (.left h)))) A.finish g₁
            with ⟨n₂,l₂,f₂⟩|⟨_,_,r,g⟩
          · have r₄ := r₃.trans (heads_left (heads_left (heads_left A.finish c) (A.f ⬝ c)) (A.b ⬝ c))
            cases f₂ with
            | stop g => exact .inr ⟨_,r₄,.late,g⟩
            | more e₂ g₂ =>
              have step₂ := Head.left (c := A.b ⬝ c) (Head.left (c := A.f ⬝ c) (Head.i (a := c)))
              cases e₂.det (stackHead w (sub_head ρ step₂))
              left
              exact ⟨_,by omega,g₂⟩
          · exact .inr ⟨_,r₃.trans (heads_left (heads_left (heads_left r c) _) _),.late,g⟩
      · exact .inr ⟨_,r₁.trans (heads_left (heads_left r c) _),.middle,g⟩
  · exact .inr ⟨_,heads_left r c,.early r,g⟩

theorem Pause.observe (h : Pause u c z v)
    (g : Along p (sub ρ v) t)
    (early : ∀ q, Walk p (sub ρ u) q → Shows p s q)
    (later : ∀ q, Walk p (sub ρ z) q → Shows p (true :: s) q) :
    Visible p s t ∧ ∃ q, Walk p (sub ρ c) q ∧ Proper q t := by
  cases h with
  | @early a r =>
    change Along p (sub ρ a ⬝ sub ρ c) t at g
    cases g with
    | app f w =>
      have l : Walk p (sub ρ u) _ :=
        (Inert.ordinary (heads_red (sub_heads ρ r))).trans (alongWalk f)
      exact ⟨⟨_,.left .here,.inl (early _ l)⟩,_,w,.inr .here⟩
  | @middle a =>
    change Along p (sub ρ a ⬝ sub ρ c ⬝ sub ρ z) t at g
    cases g with | app f w =>
      cases f with | app _ q =>
        exact ⟨⟨_,.right .here,.inr (later _ w)⟩,_,q,.inl (.right .here)⟩
  | @late a b =>
    change Along p (sub ρ a ⬝ sub ρ c ⬝ sub ρ b ⬝ sub ρ z) t at g
    cases g with | app f w =>
      cases f with | app e _ =>
        cases e with | app _ q =>
          exact ⟨⟨_,.right .here,.inr (later _ w)⟩,_,q,.inl (.left (.right .here))⟩

theorem saveDec (h : ∀ i, Dec p P (ρ i) (σ i)) (l : Dec p P x y) (r : Dec p P a b) :
    ∀ i, Dec p P (save ρ x a i) (save σ y b i)
  | 0 => l
  | 1 => r
  | i+2 => h i

theorem saveP (h : ∀ i, P (σ i)) (l : P y) (r : P b) :
    ∀ i, P (save σ y b i)
  | 0 => l
  | 1 => r
  | i+2 => h i

theorem rawShows (s : List Bool) (ρ : Nat → T)
    (r : Walk p (sub ρ (raw p s).term) t) : Shows p s t := by
  obtain ⟨_,g⟩ := (raw p s).good.subst ρ
  exact ⟨_,_,K,g,.inl r⟩

theorem inputShows (s : List Bool) (ρ : Nat → T) (x : T)
    (r : Walk p (sub ρ (raw p s).term ⬝ x) t) : Shows p s t := by
  obtain ⟨_,g⟩ := (raw p s).good.subst ρ
  exact ⟨_,_,x,g,.inr r⟩

private theorem beforeTwo (s : List Bool) (ρ : Nat → T) (x c : T) :
    sub (save ρ x c) (input (raw p s).term ⬝ .var 1) = sub ρ (raw p s).term ⬝ x ⬝ c :=
  congrArg (· ⬝ c) (sub_input ρ x c (raw p s).term)

theorem twoInputs (s : List Bool) (w : Stack p P)
    (h : ∀ i, Dec p P (ρ i) (σ i)) (ok : ∀ i, P (σ i))
    (l : Dec p P x y) (r : Dec p P a b) (py : P y) (pb : P b)
    (f : Flight p n (loopA w (sub ρ (raw p s).term ⬝ x ⬝ a)) t) :
    Advance p P n (loopB w (reset ⬝ y ⬝ b)) t := by
  let A := (raw p s).reply
  let α := save ρ x a
  let β := save σ y b
  have d := saveDec h l r
  have k := saveP ok py pb
  have call := f
  rw [← beforeTwo s ρ x a] at call
  rcases segment A α (.var 1) w call with ⟨m,lt,q⟩ | ⟨z,red,stop,q⟩
  · have firstChild := Dec.frame (p := p) (false :: s) α β d k
    have secondChild := Dec.frame (p := p) (true :: s) α β d k
    exact ⟨_,_,stackRed w (reset_run y b),.inr ⟨m,lt,
      onStack w (.app (.app r firstChild) secondChild),q⟩⟩
  · refine ⟨_,_,.refl,.inl (stackFinish (x' := sub ρ (raw p s).term ⬝ x ⬝ a) q ?_)⟩
    intro v g
    have early : ∀ t, Walk p (sub α (input (raw p s).term)) t → Shows p s t := by
      intro t e
      rw [show sub α (input (raw p s).term) = _ from sub_input ρ x a _] at e
      exact inputShows s ρ x e
    have late : ∀ t, Walk p (sub α (A.b ⬝ .var 1)) t → Shows p (true :: s) t :=
      fun _ e => rawShows (true :: s) α e
    obtain ⟨vis,_,path,part⟩ := stop.observe g early late
    have path' := (Inert.ordinary (heads_red (sub_heads α red))).trans (alongWalk g)
    rw [show sub α (input (raw p s).term ⬝ .var 1) = _ from beforeTwo s ρ x a] at path'
    refine .stop (.app (.app (.frame s ρ σ h ok) l) r) path'
      (.both r path part) vis ⟨σ,y,b,ok,py,pb,.inr (.inr ?_)⟩
    rw [← beforeTwo s σ y b]
    obtain ⟨_,_,rfl⟩ := stop.app
    exact cutTemplate d red g

theorem oneInput (s : List Bool)
    (h : ∀ i, Dec p P (ρ i) (σ i)) (ok : ∀ i, P (σ i))
    (l : Dec p P x y) (py : P y)
    (f : Flight p n (sub ρ (raw p s).term ⬝ x) t) :
    Finish p P (sub ρ (raw p s).term ⬝ x) (reset ⬝ y) t := by
  refine .stop (.app (.frame s ρ σ h ok) l) f.walk .one
    ⟨_,.here,.inl (inputShows s ρ x f.walk)⟩ ⟨σ,y,y,ok,py,py,.inr (.inl ?_)⟩
  rw [← sub_input ρ x x] at f
  rw [← sub_input σ y y]
  exact partialCut (saveDec h l l) (raw p s).reply.enter f

theorem noInputs (s : List Bool)
    (h : ∀ i, Dec p P (ρ i) (σ i)) (ok : ∀ i, P (σ i))
    (f : Flight p n (sub ρ (raw p s).term) t) :
    Finish p P (sub ρ (raw p s).term) reset t := by
  obtain ⟨_,_,head⟩ := (raw p s).good.partialHead
  exact .stop (.frame s ρ σ h ok) f.walk .none
    ⟨_,.here,.inl (rawShows s ρ f.walk)⟩
    ⟨σ,_,_,ok,ok 0,ok 0,.inl (partialCut h head f)⟩

end Terminal
