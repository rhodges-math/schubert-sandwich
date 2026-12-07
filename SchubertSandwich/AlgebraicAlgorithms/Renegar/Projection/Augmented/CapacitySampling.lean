import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.Augmented.GramCapacity
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.Augmented.GramCapacityShape

/-! # Exact sample polynomials satisfy the original Gram interpolation bounds -/

namespace PolynomialSystems

open RelativizedClasses MvPolynomial

private abbrev Flat (b : ℕ) := MvPolynomial (Fin b) ℤ

/-- The padded matrix orders and coefficient order at an original Gram address
fit the same radix, word and row-count limits. -/
theorem SamplingOriginalGramCapacity.address_fits {n b d t L B W base q : ℕ}
    (h : SamplingOriginalGramCapacity n b d t L B W base q)
    (a : Fin (sampleFactorBound n d + 1)) (c : Fin (sampleTestDegreeBound n d + 1))
    (k : Fin (samplingOriginalGramOrder n d + 1)) :
    a.val < 2 ^ samplingTarskiAddressExponent n d ∧ c.val < 2 ^ samplingTarskiAddressExponent n d ∧
      (a.val + c.val) * (a.val + c.val) ≤ 2 ^ q ∧ a.val + c.val + 1 ≤ 2 ^ q ∧ k.val < base := by
  have ha := Nat.le_of_lt_succ a.isLt
  have hc := Nat.le_of_lt_succ c.isLt
  have ht : a.val + c.val ≤ samplingOriginalGramOrder n d := Nat.add_le_add ha hc
  exact ⟨(ha.trans (Nat.le_add_right _ _)).trans_lt h.rowCount,
    (hc.trans (Nat.le_add_left _ _)).trans_lt h.rowCount, (Nat.mul_le_mul ht ht).trans h.square,
    (Nat.add_le_add_right ht _).trans h.orderWord, (Nat.le_of_lt_succ k.isLt).trans_lt h.orderRadix⟩

open scoped Polynomial in
/-- The parameter and test can both be unflattened into the retained row
format without losing any coefficient. -/
theorem samplingOriginalGramInputs_fits {n b m d t L B W base q : ℕ}
    (g : Fin m → MvPolynomial (Fin n) (Flat b)) (s : SamplingShape m n d)
    (hGB : ∀ j, (mvTotalDegreeMeasure (Fin b) ℤ).mvCoeffDegree (g j) ≤ B)
    (capacity : SamplingOriginalGramCapacity n b d t L B W base q) (target : SamplingTestTarget m) :
    let p := sampleParameterPolynomial g s
    let r := samplingTestPolynomial g s target
    (flattenUnivariate b p).totalDegree < base ∧ (flattenUnivariate b r).totalDegree < base ∧
      p.natDegree < 2 ^ samplingTarskiAddressExponent n d ∧ r.natDegree < 2 ^
        samplingTarskiAddressExponent n d := by
  intro p r
  let D := mvTotalDegreeMeasure (Fin b) ℤ
  let T := samplingTestBaseDegree n d B
  let C := samplingOriginalGramOrder n d
  let K := max 1 (2 * T)
  have hSum : C + T ≤ (C + 1) * K := by
    have hK : 0 < K := Nat.zero_lt_one.trans_le (le_max_left _ _)
    have hT : T ≤ K := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (le_max_right _ _)
    calc
      _ ≤ C * K + K := Nat.add_le_add (Nat.le_mul_of_pos_right _ hK) hT
      _ = _ := by simpa only [Nat.one_mul] using (Nat.add_mul C 1 K).symm
  have hFlat (v : (Flat b)[X]) (hDegree : v.natDegree ≤ C) (hCoeff : D.polyCoeffDegree v ≤ T) :
      (flattenUnivariate b v).totalDegree < base := by
    have h := flattenUnivariate_degree_le_of_coeff v ((D.polyCoeffDegree_le_iff _ _).mp hCoeff)
    exact (h.trans (Nat.add_le_add_left hDegree T)).trans_lt
      ((Nat.add_comm T C).le.trans_lt (hSum.trans_lt capacity.degree))
  have hP : p.natDegree ≤ C := (sampleParameterPolynomial_degree_le g s).trans
    (Nat.le_add_right _ _)
  have hR : r.natDegree ≤ C := (samplingTestPolynomial_natDegree_le g s target).trans
    (Nat.le_add_left _ _)
  have hT : sampleBaseDegreeBound n d B ≤ T :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _)
  exact ⟨hFlat p hP ((sampleParameterPolynomial_baseDegree_le D g s B hGB).trans hT),
    hFlat r hR (samplingTestPolynomial_baseDegree_le D g s B hGB target),
    hP.trans_lt capacity.rowCount, hR.trans_lt capacity.rowCount⟩

/-- The exact split atoms and one sampling shape provide every polynomial
resource hypothesis of the flattened Sylvester Gram determinant circuit. -/
theorem samplingOriginalGramPencil_fits {n b m d t L B W base q : ℕ}
    (g : Fin m → MvPolynomial (Fin n) (Flat b)) (s : SamplingShape m n d)
    (hd : 1 < d) (hn : n + 2 ≤ t) (hm : WithinExponent L m) (hD : WithinExponent L d)
    (hGd : ∀ j, (g j).totalDegree ≤ d - 1)
    (hGB : ∀ j, (mvTotalDegreeMeasure (Fin b) ℤ).mvCoeffDegree (g j) ≤ B)
    (hGW : ∀ j, ((intMagnitudeMeasure.mvCoefficients (Fin b)).mvCoefficients (Fin n)).weight
      (g j) ≤ 2 ^ W)
    (capacity : SamplingOriginalGramCapacity n b d t L B W base q) (target : SamplingTestTarget m)
    (a : Fin (sampleFactorBound n d + 1)) (c : Fin (sampleTestDegreeBound n d + 1)) :
    let A := (sampleParameterPolynomial g s).sylvester (samplingTestPolynomial g s target)
      a.val c.val
    let pencil := flattenedCharPencil (A.transpose * A)
    let count := base ^ (b + 1)
    let bits := samplingOriginalGramSampleBits n b d t L W base
    (∀ i j, (pencil i j).totalDegree < base) ∧ pencil.det.totalDegree < base ∧
      (∀ i : Fin count, |(radixMatrixSample base pencil (i.val : ℤ)).det| ≤ 2 ^ bits) := by
  let D := mvTotalDegreeMeasure (Fin b) ℤ
  let M := intMagnitudeMeasure.mvCoefficients (Fin b)
  let A := samplingResultantWeight m n d (2 ^ W)
  let U := samplingTestWeight n d A (2 ^ W)
  have hA : (M.mvCoefficients (Option (Fin n))).weight (sampleResultantCoefficient g s) ≤ A :=
    sampleResultantCoefficient_weight_le M g s _ hd (Nat.two_pow_pos _) hGd hGW
  have hP : M.polyCoefficients.weight (sampleParameterPolynomial g s) ≤ U := by
    apply (sampleParameterPolynomial_weight_le M g s A hA).trans
    exact (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans (Nat.le_add_right _ _)
  have hT : M.polyCoefficients.weight (samplingTestPolynomial g s target) ≤ U :=
    samplingTestPolynomial_weight_le M g s A _ hA hGW target
  have hProjection : ScaledExponent W (2 ^ (64 * samplingDimensionExponent t L))
      (samplingProjectionWeight n d A (2 ^ W)) :=
    (samplingProjection_scaledExponent (W := W) hn hm hD).mono (samplingProjectionHeightFactor_le
      hn hD)
  have hU : U ≤ 2 ^ samplingChartCoefficientBits t L W :=
    hProjection.narrow (Nat.le_add_right _ _)
  have hBaseD : sampleBaseDegreeBound n d B ≤ samplingTestBaseDegree n d B :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _)
  exact sylvesterGramPencil_fits (sampleParameterPolynomial g s) (samplingTestPolynomial g s target)
    capacity.radix (Nat.add_le_add (Nat.le_of_lt_succ a.isLt) (Nat.le_of_lt_succ c.isLt))
    capacity.orderExponent capacity.degree
    ((sampleParameterPolynomial_baseDegree_le D g s B hGB).trans hBaseD)
    (samplingTestPolynomial_baseDegree_le D g s B hGB target) (hP.trans hU) (hT.trans hU)

end PolynomialSystems
