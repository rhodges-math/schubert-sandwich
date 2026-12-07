import SchubertSandwich.AnalyticNullSets.BinomialIdentities
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! # Commutation and adjoints of binomial sums

Every binomial sum commutes with any element commuting with its argument. Taking
adjoints conjugates the scalar exponent and takes the adjoint of the argument.
-/

namespace AnalyticNullSets

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedRing E] [NormedAlgebra 𝕜 E]

/-- A binomial power commutes with every element commuting with its argument. -/
theorem binomialPower_commute_right (a : 𝕜) {x y : E} (hxy : Commute x y) :
    Commute x (binomialPower a y) := by
  rw [binomialPower_eq_tsum]
  exact Commute.tsum_right x fun n => (hxy.pow_right n).smul_right (Ring.choose a n)

/-- A binomial square root commutes with every element commuting with its argument. -/
theorem binomialSqrt_commute_right {x y : E} (hxy : Commute x y) :
    Commute x (binomialSqrt (𝕜 := 𝕜) y) :=
  binomialPower_commute_right (1 / 2 : 𝕜) hxy.neg_right

variable [StarRing E] [ContinuousStar E] [StarModule 𝕜 E]

/-- Taking the adjoint of a binomial power conjugates its exponent and its argument. -/
theorem star_binomialPower (a : 𝕜) (x : E) :
    star (binomialPower a x) = binomialPower (star a) (star x) := by
  rw [binomialPower_eq_tsum, binomialPower_eq_tsum, tsum_star]
  apply tsum_congr
  intro n
  rw [star_smul, star_pow]
  have hchoose : star (Ring.choose a n) = Ring.choose (star a) n :=
    Ring.map_choose (starRingEnd 𝕜) a n
  rw [hchoose]

/-- Taking the adjoint commutes with the binomial square-root series. -/
theorem star_binomialSqrt (x : E) :
    star (binomialSqrt (𝕜 := 𝕜) x) = binomialSqrt (𝕜 := 𝕜) (star x) := by
  simp [binomialSqrt, star_binomialPower]

/-- The binomial square root of a self-adjoint element is self-adjoint. -/
theorem binomialSqrt_selfAdjoint {x : E} (hx : star x = x) :
    star (binomialSqrt (𝕜 := 𝕜) x) = binomialSqrt (𝕜 := 𝕜) x := by
  rw [star_binomialSqrt, hx]

end AnalyticNullSets
