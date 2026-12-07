import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Capacity.Precision
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedFlattenBounds
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.CapacityFlatten

/-! # The common radix covers the sparse inputs as flattened polynomials -/

namespace PolynomialSystems

open RelativizedClasses MvPolynomial Polynomial
open scoped Polynomial

/-- The address budget and input degree bound leave enough radix space for the flattened Sturm
degree. -/
theorem samplingSturmFlatDegree_lt {m n d t L B W V base : ℕ}
    (hn : n + 2 ≤ t) (hm : WithinExponent L m) (hd : WithinExponent L d)
    (hB : WithinExponent L B) (hW : WithinExponent V (W + 1))
    (hBase : 2 ^ (128 * (samplingDimensionExponent t L + 2)) ≤ base) :
    2 ^ samplingTarskiAddressExponent n d + samplingSturmInputDegree n d B < base := by
  let H := samplingDimensionExponent t L
  let cap := 2 ^ samplingTarskiAddressExponent n d
  let I := samplingSturmInputDegree n d B
  obtain ⟨hCount, hDegree, _⟩ := samplingSturmColumnBudgets hn hm hd hB hW
  have hCap : WithinExponent (4 * H + 10) cap := hCount.narrow
    ((Nat.le_succ cap).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 8)))
  have hInput : WithinExponent (69 * H + 122) I := hDegree.narrow
    ((Nat.le_mul_of_pos_right I (pow_pos (by simp [sturmColumnFrameScale]) 10)).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos (sturmColumnOrderBudget cap))))
  have hSum := hCap.add hInput
  have hExponent : max (4 * H + 10) (69 * H + 122) + 1 < 128 * (H + 2) := by omega
  exact hSum.trans_lt ((Nat.pow_lt_pow_right (by decide) hExponent).trans_le hBase)

/-- Both univariate arguments can be decoded from their flattened addressed records. -/
theorem samplingSturmInput_flatten_lt {vars m n d t L B W base : ℕ}
    (g : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin vars) ℤ)) (s : SamplingShape m n d)
    (query : Fin (sparseSturmQueryCount (sparseProjectionTestCount m n d) (sampleFactorBound n d)))
    (hd : 1 < d) (hn : n + 2 ≤ t) (hm : WithinExponent L m) (hD : WithinExponent L d)
    (hGd : ∀ i, (g i).totalDegree ≤ d - 1)
    (hGB : ∀ i, (mvTotalDegreeMeasure (Fin vars) ℤ).mvCoeffDegree (g i) ≤ B)
    (hGW : ∀ i, ((intMagnitudeMeasure.mvCoefficients (Fin vars)).mvCoefficients (Fin n)).weight
      (g i) ≤ 2 ^ W)
    (hRadix : 2 ^ samplingTarskiAddressExponent n d + samplingSturmInputDegree n d B < base) :
    (flattenUnivariate vars (sampleParameterPolynomial g s)).totalDegree < base ∧
      (flattenUnivariate vars (samplingRootSparsePolynomial g s query)).totalDegree < base := by
  let D := mvTotalDegreeMeasure (Fin vars) ℤ
  let M := intMagnitudeMeasure.mvCoefficients (Fin vars)
  obtain ⟨hp, hg', hpB, hgB, _, _⟩ := samplingSturmInputs_bounds D M g s query hd hn hm hD
    hGd hGB hGW
  have bound (p : Polynomial (MvPolynomial (Fin vars) ℤ))
      (hDegree : p.natDegree ≤ 2 ^ samplingTarskiAddressExponent n d)
      (hc : D.polyCoeffDegree p ≤ samplingSturmInputDegree n d B) :
      (flattenUnivariate vars p).totalDegree < base := by
    have h := flattenUnivariate_degree_le_of_coeff p ((D.polyCoeffDegree_le_iff _ _).mp hc)
    exact h.trans_lt ((Nat.add_comm _ _).le.trans_lt ((Nat.add_le_add hDegree le_rfl).trans_lt
      hRadix))
  exact ⟨bound _ hp.le hpB, bound _ hg'.le hgB⟩

end PolynomialSystems
