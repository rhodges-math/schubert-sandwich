import SchubertSandwich.PolynomialSystems.Elimination.DiagonalMomentPolynomials
import SchubertSandwich.PolynomialSystems.SimpleRoots
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # The even-degree coercive moment objective -/

namespace PolynomialSystems

open MvPolynomial Set

variable {n d : ℕ}

/-- The fixed objective is the pure-power part of a diagonal moment constraint. -/
noncomputable def diagonalMomentObjective (d : ℕ) (a : ℝ) : MvPolynomial (Fin n) ℝ :=
  diagonalMomentConstraint d a - 1

/-- The objective evaluates to the weighted sum of pure powers. -/
theorem aeval_diagonalMomentObjective (a : ℝ) (x : Fin n → ℝ) :
    aeval x (diagonalMomentObjective d a) = ∑ j, a ^ (j.val + 1) * x j ^ d := by
  simp [diagonalMomentObjective, diagonalMomentConstraint]

/-- Even powers and positive row values make every diagonal constraint at least one. -/
theorem one_le_aeval_diagonalMomentConstraint (hd : Even d) {a : ℝ} (ha : 0 ≤ a) (x : Fin n → ℝ) :
    1 ≤ aeval x (diagonalMomentConstraint d a) := by
  simp only [diagonalMomentConstraint, map_add, map_one, map_sum, map_mul, aeval_C,
    Algebra.algebraMap_self_apply, map_pow, aeval_X]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ =>
    mul_nonneg (pow_nonneg ha _) (hd.pow_nonneg (x i)))

/-- Every closed sublevel of the positive even-degree objective is compact. -/
theorem isCompact_momentObjective_sublevel (hd : 0 < d) (he : Even d)
    {a : ℝ} (ha : 1 ≤ a) (bound : ℝ) :
    IsCompact {x : Fin n → ℝ | aeval x (diagonalMomentObjective d a) ≤ bound} := by
  let radius := max (1 : ℝ) bound
  have hr : 0 ≤ radius := zero_le_one.trans (le_max_left _ _)
  have hcont : Continuous (fun x : Fin n → ℝ => aeval x (diagonalMomentObjective d a)) :=
    continuous_iff_continuousAt.mpr fun x => (aeval_hasStrictFDerivAt _ x).continuousAt
  apply (isCompact_closedBall (0 : Fin n → ℝ) radius).of_isClosed_subset (isClosed_le hcont
    continuous_const)
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr]
  intro j
  rw [Real.norm_eq_abs]
  change aeval x (diagonalMomentObjective d a) ≤ bound at hx
  rw [aeval_diagonalMomentObjective] at hx
  have hpow j' : 0 ≤ x j' ^ d := he.pow_nonneg _
  have hcoef j' : 1 ≤ a ^ ((j' : Fin n).val + 1) := one_le_pow₀ ha
  have hle : x j ^ d ≤ bound := calc
    _ ≤ a ^ (j.val + 1) * x j ^ d := by
      simpa only [one_mul] using (mul_le_mul_of_nonneg_right (hcoef j) (hpow j))
    _ ≤ ∑ i, a ^ (i.val + 1) * x i ^ d := Finset.single_le_sum
      (f := fun i : Fin n => a ^ (i.val + 1) * x i ^ d)
      (fun i _ => mul_nonneg (zero_le_one.trans (hcoef i)) (hpow i)) (Finset.mem_univ _)
    _ ≤ bound := hx
  by_contra! hn
  have ha' : 1 ≤ |x j| := (le_max_left (1 : ℝ) bound).trans hn.le
  have hp : |x j| ≤ x j ^ d := by
    rw [← he.pow_abs]
    simpa only [pow_one] using pow_le_pow_right₀ ha' (Nat.succ_le_of_lt hd)
  exact (not_le_of_gt hn) (hp.trans (hle.trans (le_max_right _ _)))

end PolynomialSystems
