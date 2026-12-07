import SchubertSandwich.RelativizedClasses.ZimandExponents
import Complexitylib.Classes.Containments
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Exponential time with a linear exponent -/

namespace RelativizedClasses

open Asymptotics Complexity Filter
open scoped Complexity

/-- Exponential time with a linear exponent is contained in exponential time. -/
theorem E_subset_EXP : E ⊆ EXP := by
  intro language hE
  obtain ⟨c, hc⟩ := Set.mem_iUnion.mp hE
  apply Set.mem_iUnion.mpr
  refine ⟨2, DTIME_mono ?_ hc⟩
  apply IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop c] with n hn
  simp only [Real.norm_natCast, one_mul]
  exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
    (by simpa only [pow_two] using Nat.mul_le_mul_right n hn)

end RelativizedClasses
