import SchubertSandwich.Paper.IntervalSchubertCode
import SchubertSandwich.SchubertIntersections.MonkPaths
import Mathlib.SetTheory.Cardinal.NatCard

/-! # The rank-three zero coefficient used for empty interval rows -/

namespace Sandwich

open SchubertIntersections

/-- The fixed triple uses the simple reflection at the first cut. -/
theorem emptyRowTriple_middle :
    emptyRowTriple 1 =
      (((List.ofFn fun _ : Fin 1 => (0 : Fin (3 - 1))).map simpleCutSwap).prod) := rfl

/-- No crossing chain reaches the chosen fixed target. It has the same value as the
source at position zero, while a cover at the first cut must exchange that position. -/
theorem emptyRowTriple_chain_count :
    Nat.card {edges : Fin 1 → Fin 3 × Fin 3 //
      MonkChain (fun _ => (0 : Fin 2)) (emptyRowTriple 0) (emptyRowTriple 2) edges} = 0 := by
  apply Finite.card_eq_zero_iff.mpr
  refine ⟨?_⟩
  intro chain
  let edge := chain.val 0
  have hstep := chain.property.2 0
  have hleft : edge.1 = 0 := by
    have hle : edge.1.val ≤ 0 := hstep.2.1
    exact Fin.ext (by omega)
  have hne : edge.2 ≠ 0 := by
    have hlt : 0 < edge.2.val := hstep.2.2.1
    intro heq
    rw [heq] at hlt
    omega
  have hend := chain.property.1
  change monkPathVertex (emptyRowTriple 0) chain.val ((0 : Fin 1).val + 1) =
    emptyRowTriple 2 at hend
  rw [monkPathVertex_succ _ _ (0 : Fin 1), Fin.val_zero, monkPathVertex_zero] at hend
  have happly := congrArg (fun f : Equiv.Perm (Fin 3) => f 0) hend
  change (emptyRowTriple 0) (Equiv.swap edge.1 edge.2 0) = (emptyRowTriple 2) 0 at happly
  have hstay : emptyRowTriple 2 0 = emptyRowTriple 0 0 := rfl
  rw [hleft, Equiv.swap_apply_left, hstay] at happly
  exact hne ((emptyRowTriple 0).injective happly)

end Sandwich
