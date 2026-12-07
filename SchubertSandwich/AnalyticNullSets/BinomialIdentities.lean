import SchubertSandwich.AnalyticNullSets.BinomialSquareRoot
import Mathlib.Tactic.Ring

/-! # Algebraic identities for convergent binomial series

Cauchy multiplication and the scalar Vandermonde identity add the binomial exponents,
even in a noncommutative algebra, since only powers of one algebra element occur.
-/

namespace AnalyticNullSets

open Set FormalMultilinearSeries
open scoped Topology

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedRing E] [NormedAlgebra 𝕜 E] [CompleteSpace E]

/-- Multiplying two convergent binomial powers adds their scalar exponents. -/
theorem binomialPower_add (a b : 𝕜) {x : E} (hx : ‖x‖ < 1) :
    binomialPower (a + b) x = binomialPower a x * binomialPower b x := by
  rw [binomialPower_eq_tsum, binomialPower_eq_tsum, binomialPower_eq_tsum,
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (binomialPower_summable_norm a hx) (binomialPower_summable_norm b hx)]
  apply tsum_congr
  intro n
  rw [Ring.add_choose_eq n (Commute.all a b), Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro ij hij
  rw [smul_mul_smul_comm, ← pow_add, Finset.mem_antidiagonal.mp hij]

omit [CompleteSpace E] in
/-- Binomial power with exponent one is the affine expression `1 + x`. -/
theorem binomialPower_one (x : E) : binomialPower (1 : 𝕜) x = 1 + x := by
  rw [binomialPower_eq_tsum]
  have hzero : ∀ n : ℕ, 2 ≤ n → Ring.choose (1 : 𝕜) n = 0 := by
    intro n hn
    rw [← Nat.cast_one, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
  rw [tsum_eq_sum (s := ({0, 1} : Finset ℕ)) (fun n hn => ?_)]
  · simp
  · have hn0 : n ≠ 0 := by intro h; exact hn (by simp [h])
    have hn1 : n ≠ 1 := by intro h; exact hn (by simp [h])
    rw [hzero n (by omega), zero_smul]

/-- The binomial square root of `1 - x`, given by its convergent power series. -/
noncomputable def binomialSqrt (x : E) : E := binomialPower (1 / 2 : 𝕜) (-x)

/-- The square of the binomial square root is exactly `1 - x` inside the unit ball. -/
theorem binomialSqrt_sq {x : E} (hx : ‖x‖ < 1) : binomialSqrt (𝕜 := 𝕜) x ^ 2 = 1 - x := by
  have h := binomialPower_add (1 / 2 : 𝕜) (1 / 2 : 𝕜) (by simpa using hx : ‖-x‖ < 1)
  have hsum : (1 / 2 : 𝕜) + 1 / 2 = 1 := by norm_num
  rw [hsum, binomialPower_one] at h
  simpa only [binomialSqrt, sq, sub_eq_add_neg] using h.symm

/-- The binomial square root is analytic at every point of the open unit ball. -/
theorem binomialSqrt_analyticAt {x : E} (hx : ‖x‖ < 1) :
    AnalyticAt 𝕜 (binomialSqrt (𝕜 := 𝕜) : E → E) x := by
  exact (binomialPower_analyticAt (1 / 2 : 𝕜) (by simpa using hx : ‖-x‖ < 1)).comp
    (f := fun y : E => -y) ((-ContinuousLinearMap.id 𝕜 E).analyticAt x)

end AnalyticNullSets
