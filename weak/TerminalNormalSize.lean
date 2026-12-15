import TerminalNormalMatrix

/-! Count every letter and application as one node. The normal family
    contains one term of each sufficiently large odd size. -/
namespace Terminal.NormalInput
open WeakCL T

def nodes : T → Nat
  | .app u v => nodes u + nodes v + 1
  | _ => 1

def apps : T → Nat
  | .app u v => apps u + apps v + 1
  | _ => 0

theorem nodes_apps (t : T) : nodes t = 2 * apps t + 1 := by
  induction t with
  | app a b l r =>
    rw [nodes,apps,l,r,Nat.mul_add,Nat.mul_add,Nat.mul_one]
    rw [Nat.add_add_add_comm _ 1 _ 1]
  | _ => rfl

theorem apps_plug (c : Ctx) (t : T) : apps (c.plug t) = apps (c.plug K) + apps t := by
  induction c with
  | hole => exact (Nat.zero_add _).symm
  | left c b h =>
    simp only [Ctx.plug,apps,h,Nat.add_left_comm,Nat.add_comm]
  | right a c h =>
    simp only [Ctx.plug,apps,h,Nat.add_left_comm,Nat.add_comm]

theorem chain_apps (n : Nat) : apps (chain n) = n := by
  induction n with
  | zero => rfl
  | succ _ h => rw [chain,apps,show apps S = 0 from rfl,h,Nat.zero_add]

/-- The intercept counts the application nodes of the first input. -/
theorem size (f : Prim 4) (e : Nat) :
    nodes (input f e) = 2 * (apps (input f 0) + e) + 1 := by
  rw [nodes_apps,input,apps_plug,chain_apps]
  rfl

theorem injective (f : Prim 4) {e d : Nat} (h : input f e = input f d) : e = d := by
  have w := congrArg apps h
  rw [input,input,apps_plug _ (chain e),apps_plug _ (chain d),chain_apps,chain_apps] at w
  exact Nat.add_left_cancel w

end Terminal.NormalInput
