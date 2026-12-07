import SchubertSandwich.PolynomialSystems.Roadmaps.PowerDeformation
import SchubertSandwich.RealAlgebraicSets.Roadmaps.InfinitesimalBounds

/-! # Leading terms and box bounds for weak-inequality perturbations -/

namespace RealAlgebraicSets

open PolynomialSystems MvPolynomial Finset

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {n : ℕ}

/-- The positive even-power polynomial added to a weak inequality. -/
noncomputable def positivePowerPenalty (w : Fin n → K) (d : ℕ) : MvPolynomial (Fin n) K :=
  1 + weightedPowerPolynomial w d

/-- The perturbed row uses a signed multiple of the positive penalty. -/
noncomputable def weakPowerPerturbation (p : MvPolynomial (Fin n) K)
    (t : K) (w : Fin n → K) (d : ℕ) : MvPolynomial (Fin n) K :=
  p + C t * positivePowerPenalty w d

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The perturbation has degree at most its prescribed leading degree. -/
theorem totalDegree_weakPowerPerturbation_le (p : MvPolynomial (Fin n) K) (t : K)
    (w : Fin n → K) {d : ℕ} (hp : p.totalDegree ≤ d) :
    (weakPowerPerturbation p t w d).totalDegree ≤ d := by
  refine (totalDegree_add _ _).trans (max_le hp ?_)
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  exact (totalDegree_add _ _).trans (max_le (by simp) (weightedPowerPolynomial_isHomogeneous w
    d).totalDegree_le)

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The leading homogeneous component is exactly the scaled
weighted power polynomial. -/
theorem weakPowerPerturbation_homogeneousPart (p : MvPolynomial (Fin n) K) (t : K)
    (w : Fin n → K) {d : ℕ} (hp : p.totalDegree < d) :
    homogeneousComponent d (weakPowerPerturbation p t w d) =
      weightedPowerPolynomial (fun i => t * w i) d := by
  have hd : 0 < d := (Nat.zero_le _).trans_lt hp
  rw [weakPowerPerturbation, map_add, homogeneousComponent_eq_zero _ _ hp, zero_add,
    homogeneousComponent_C_mul, positivePowerPenalty, map_add, homogeneousComponent_eq_zero _ _
      (by simpa),
    zero_add, homogeneousComponent_of_mem (weightedPowerPolynomial_isHomogeneous w d),
      ite_eq_left rfl]
  simp only [weightedPowerPolynomial, mul_sum, map_mul, mul_assoc]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Evaluation of a penalty is one plus its weighted power sum. -/
theorem eval_positivePowerPenalty (w : Fin n → K) (d : ℕ) (x : Fin n → K) :
    eval x (positivePowerPenalty w d) = 1 + ∑ i, w i * x i ^ d := by
  simp [positivePowerPenalty, weightedPowerPolynomial]

/-- Nonnegative weights and an even exponent make the penalty positive. -/
theorem eval_positivePowerPenalty_pos {w : Fin n → K} {d : ℕ} (hd : Even d)
    (hw : ∀ i, 0 ≤ w i) (x : Fin n → K) : 0 < eval x (positivePowerPenalty w d) := by
  rw [eval_positivePowerPenalty]
  exact add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun i _ => mul_nonneg (hw i) (hd.pow_nonneg _))

/-- Weights at most one give a common upper bound throughout a box. -/
theorem eval_positivePowerPenalty_le {w : Fin n → K} {d : ℕ} (hd : Even d)
    (hw : ∀ i, w i ≤ 1) {R : K} (x : Fin n → K) (hx : ∀ i, |x i| ≤ R) :
    eval x (positivePowerPenalty w d) ≤ 1 + (n : K) * R ^ d := by
  rw [eval_positivePowerPenalty]
  apply add_le_add_right
  calc
    _ ≤ ∑ _i : Fin n, R ^ d := by
      apply sum_le_sum
      intro i _
      calc
        w i * x i ^ d ≤ 1 * x i ^ d := mul_le_mul_of_nonneg_right (hw i) (hd.pow_nonneg _)
        _ ≤ R ^ d := by
          rw [one_mul, ← abs_of_nonneg (hd.pow_nonneg (x i)), abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hx i) _
    _ = _ := by simp

/-- The quadratic ball row has strictly smaller degree than the
chosen power perturbation. -/
noncomputable def quadraticBallRow (R : K) : MvPolynomial (Fin n) K :=
  C (R ^ 2) - weightedPowerPolynomial (fun _ => 1) 2

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Evaluation of the ball row gives the squared-radius slack. -/
theorem eval_quadraticBallRow (R : K) (x : Fin n → K) :
    eval x (quadraticBallRow R) = R ^ 2 - ∑ i, x i ^ 2 := by
  simp [quadraticBallRow, weightedPowerPolynomial]

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- The ball row has total degree at most two. -/
theorem totalDegree_quadraticBallRow_le (R : K) :
    (quadraticBallRow (n := n) R).totalDegree ≤ 2 := by
  apply (totalDegree_sub _ _).trans
  apply max_le
  · rw [totalDegree_C]
    exact Nat.zero_le _
  · exact (weightedPowerPolynomial_isHomogeneous _ _).totalDegree_le

/-- Subtracting a nonnegative penalty from the ball row preserves its
coordinatewise radius bound. -/
theorem abs_le_of_weakPowerPerturbation_ball {R γ : K} (hR : 0 ≤ R) (hγ : 0 ≤ γ)
    {w : Fin n → K} {d : ℕ} (hd : Even d) (hw : ∀ i, 0 ≤ w i)
    (x : Fin n → K) (hx : 0 ≤ eval x (weakPowerPerturbation (quadraticBallRow R) (-γ) w d)) :
    ∀ i, |x i| ≤ R := by
  have hball : ∑ i, x i ^ 2 ≤ R ^ 2 := by
    rw [weakPowerPerturbation, map_add, map_mul, eval_C, eval_quadraticBallRow, neg_mul] at hx
    linarith [mul_nonneg hγ (eval_positivePowerPenalty_pos hd hw x).le]
  intro i
  have hi : x i ^ 2 ≤ ∑ j, x j ^ 2 := single_le_sum (fun j _ => sq_nonneg (x j)) (mem_univ i)
  have habs : |x i| ^ 2 ≤ R ^ 2 := by simpa only [sq_abs] using hi.trans hball
  by_contra! h
  exact (not_lt_of_ge habs) (pow_lt_pow_left₀ h hR (by decide))

end RealAlgebraicSets
