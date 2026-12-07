import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.CapacityFlatten
import SchubertSandwich.PolynomialSystems.Elimination.ProjectionHeightSize
import SchubertSandwich.PolynomialSystems.Elimination.SamplingChartBaseDegree
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.ProjectedChart.Port
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.GridMagnitude

/-! # The projected chart sources fit one coefficient and exponent budget -/

namespace PolynomialSystems

open MvPolynomial Polynomial

private abbrev Base (v : ℕ) := MvPolynomial (Fin v) ℤ

/-- Direction substitution preserves both degree bounds and multiplies the
coefficient weight by at most the moment-curve factor. -/
theorem projectedChartSource_bounds {K : Type*} [CommRing K] {n F B A a C : ℕ}
    (D : DegreeMeasure K) (M : MagnitudeMeasure K) (R : MvPolynomial (Option (Fin n)) K)
    (hd : R.totalDegree ≤ F) (hB : D.mvCoeffDegree R ≤ B)
    (hA : (M.mvCoefficients _).weight R ≤ A) (ha : a ≤ C) (hC : 1 ≤ C)
    (i : Option (Fin n)) :
    let p := projectedChartSource R a i
    p.natDegree ≤ F ∧ D.polyCoeffDegree p ≤ B ∧
      M.polyCoefficients.weight p ≤ (F + 1) * A * (C ^ n) ^ F := by
  intro p
  let P := i.elim R (fun j => pderiv (some j) R)
  let u := projectiveLift (Polynomial.X : Polynomial K) (fun j : Fin n => Polynomial.C
    (momentDirection a j : K))
  have hPD : P.totalDegree ≤ F := by
    rcases i with _ | j
    · exact hd
    · exact ((pderiv_totalDegree_lt _ _).trans (Nat.sub_le _ _)).trans hd
  have hPB : D.mvCoeffDegree P ≤ B := by
    rcases i with _ | j
    · exact hB
    · exact (D.mvCoeffDegree_pderiv_le _ _).trans hB
  have hPA : (M.mvCoefficients _).weight P ≤ (F + 1) * A := by
    rcases i with _ | j
    · exact hA.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
    · exact (M.mvWeight_pderiv_le R (some j)).trans (Nat.mul_le_mul (hd.trans (Nat.le_succ _)) hA)
  have he : p = aeval u P := by
    rcases i with _ | j <;> rfl
  rw [he]
  constructor
  · have hU (j : Option (Fin n)) : (u j).natDegree ≤ 1 := by
      cases j
      · exact Polynomial.natDegree_X_le
      · rw [show u (some _) = Polynomial.C _ from rfl, Polynomial.natDegree_C]
        decide
    simpa only [Nat.mul_one, Nat.one_mul] using natDegree_substitute_le P hPD u hU
  constructor
  · have hU (j : Option (Fin n)) : D.polyCoeffDegree (u j) ≤ 0 := by
      cases j
      · exact D.polyCoeffDegree_X.le
      · apply (D.polyCoeffDegree_const_le _).trans
        apply (D.degree_pow _ _).trans
        rw [D.degree_natCast, Nat.mul_zero]
    exact ((D.polyCoeffDegree_aeval_le P u 0 hU).trans_eq (by
      rw [Nat.mul_zero, Nat.add_zero])).trans hPB
  · have hPos : 0 < C := Nat.zero_lt_of_lt hC
    have hPow : 1 ≤ C ^ n := Nat.pow_pos hPos
    have hU (j : Option (Fin n)) : M.polyCoefficients.weight (u j) ≤ C ^ n := by
      cases j with
      | none =>
        change M.polyCoefficients.weight Polynomial.X ≤ _
        rw [M.polyWeight_X]
        exact hPow
      | some j =>
        change M.polyCoefficients.weight (Polynomial.C ((a : K) ^ j.val)) ≤ _
        rw [M.polyWeight_C]
        exact (M.weight_pow_le _ _).trans
          ((Nat.pow_le_pow_left ((M.weight_natCast_le _).trans ha) _).trans
            (Nat.pow_le_pow_right hPos j.isLt.le))
    have h := M.weight_eval₂_le M.polyCoefficients Polynomial.C u P (C ^ n)
      (fun r => (M.polyWeight_C r).le) hPow hU
    exact h.trans (Nat.mul_le_mul hPA (Nat.pow_le_pow_right (Nat.pow_pos hPos) hPD))

/-- The magnitude bound for the projected input is already part of the
projection weight budget. -/
abbrev samplingChartCoefficientBits (t L W : ℕ) : ℕ := (W + 1) * 2 ^ (64 * samplingDimensionExponent
    t L)

/-- All projected source coefficients and their radix addresses fit before
the Taylor derivative is taken. -/
theorem samplingProjectedChartInputs_bounds {v n m d t L B W : ℕ}
    (g : Fin m → MvPolynomial (Fin n) (Base v)) (s : SamplingShape m n d)
    (hd : 1 < d) (hn : n + 2 ≤ t) (hm : WithinExponent L m) (hD : WithinExponent L d)
    (hGd : ∀ j, (g j).totalDegree ≤ d - 1)
    (hGbase : ∀ j, (mvTotalDegreeMeasure (Fin v) ℤ).mvCoeffDegree (g j) ≤ B)
    (hGw : ∀ j, ((intMagnitudeMeasure.mvCoefficients (Fin v)).mvCoefficients (Fin n)).weight
      (g j) ≤ 2 ^ W)
    (base : ℕ) (i : Option (Fin n)) :
    let p := projectedChartSource (sampleResultantCoefficient g s) s.direction.val i
    (flattenUnivariate v p).totalDegree ≤ sampleBaseDegreeBound n d B + sampleFactorBound n d ∧
      ∀ k, ((radixPolynomial base (flattenUnivariate v p)).coeff k).natAbs ≤ 2 ^
        samplingChartCoefficientBits t L W := by
  intro p
  let D := mvTotalDegreeMeasure (Fin v) ℤ
  let M := intMagnitudeMeasure.mvCoefficients (Fin v)
  let R := sampleResultantCoefficient g s
  let A := samplingResultantWeight m n d (2 ^ W)
  let F := sampleFactorBound n d
  have hA : (M.mvCoefficients (Option (Fin n))).weight R ≤ A :=
    sampleResultantCoefficient_weight_le M g s _ hd (Nat.two_pow_pos _) hGd hGw
  have h := projectedChartSource_bounds D M R (sampleResultantCoefficient_degree_le g s)
    (sampleResultantCoefficient_baseDegree_le D g s B hGbase) hA s.direction.isLt.le
      (Nat.succ_pos _) i
  constructor
  · exact (flattenUnivariate_degree_le_of_coeff p (D.polyCoeffDegree_le_iff _ _ |>.mp h.2.1)).trans
      (Nat.add_le_add_left h.1 _)
  · intro k
    have hProjection : ScaledExponent W (2 ^ (64 * samplingDimensionExponent t L))
        (samplingProjectionWeight n d A (2 ^ W)) :=
      (samplingProjection_scaledExponent (W := W) hn hm hD).mono (samplingProjectionHeightFactor_le
        hn hD)
    apply (intMagnitudeMeasure.polyWeight_coeff_le _ k).trans
    apply (radixPolynomial_weight_le base _).trans
    apply (flattenUnivariate_weight_le p).trans
    apply h.2.2.trans
    apply hProjection.narrow
    change (F + 1) * A * samplingDirectionWeight n d ≤ _
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := F)))).trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

end PolynomialSystems
