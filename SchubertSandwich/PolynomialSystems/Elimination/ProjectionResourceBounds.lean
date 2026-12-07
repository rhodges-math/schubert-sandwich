import SchubertSandwich.PolynomialSystems.Elimination.ProjectionBaseDegree
import SchubertSandwich.PolynomialSystems.Elimination.SamplingOrdinals
import SchubertSandwich.PolynomialSystems.Elimination.ExponentialBounds

/-! # Exponential bounds for one family of projection tests -/

namespace PolynomialSystems

open WithinExponent

/-- The two resultant dimensions fit a common binary capacity. -/
theorem projectionDimension_exponent {n d t L : ℕ}
    (hn : n + 2 ≤ t) (hd : WithinExponent L d) :
    let H := (2 * t + L + 4) * (t + 1)
    WithinExponent H (sampleFactorBound n d) ∧
      WithinExponent H (resultantMatrixBound (n + 1) (sampleEquationDegree n d)) := by
  dsimp only
  have hN : WithinExponent t (n + 2) := (self t).narrow hn
  have hTwo : WithinExponent 1 2 := le_rfl
  have hDeg : WithinExponent (1 + L + t) (sampleEquationDegree n d) :=
    ((hTwo.mul hd).mul hN).narrow (by
      change 2 * d * (1 + (n + 1)) - 1 ≤ 2 * d * (n + 2)
      rw [show 1 + (n + 1) = n + 2 by omega]
      exact Nat.sub_le _ _)
  have hD : WithinExponent ((1 + L + t) * (n + 1)) (sampleFactorBound n d) :=
    hDeg.pow (n + 1)
  have hSize : WithinExponent (2 * t + L + 4)
      (affineResultantDegree (n + 1) (sampleEquationDegree n d) + 1) := by
    have h := ((hN.narrow (Nat.le_succ (n + 1))).mul
      (hDeg.narrow (Nat.sub_le (sampleEquationDegree n d) 1))).succ.succ
    apply h.mono
    omega
  constructor
  · apply hD.mono
    exact Nat.mul_le_mul (by omega) (by omega)
  · apply (hSize.pow (n + 1)).mono
    exact Nat.mul_le_mul_left _ (by omega)

private theorem projectionSize_exponent {m n d t L : ℕ}
    (hn : n + 2 ≤ t) (hm : WithinExponent L m) (hd : WithinExponent L d) :
    let H := (2 * t + L + 4) * (t + 1)
    WithinExponent (24 * H) (samplingProjectionOrdinal m n d).size := by
  dsimp only
  let H := (2 * t + L + 4) * (t + 1)
  obtain ⟨hD, hN⟩ := projectionDimension_exponent hn hd
  have hH : 2 * t + L + 4 ≤ H := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hn' : WithinExponent t n := (self t).narrow (by omega)
  have hT : WithinExponent (H + L) (sampleTestDegreeBound n d) :=
    hD.mul (max_le (one L) hd)
  have hM : WithinExponent (L + 4) (6 * m + 3) := by
    have h := ((show WithinExponent 3 6 by decide).mul hm).add (show WithinExponent 2 3 by decide)
    exact h.mono (by omega)
  have hRows : WithinExponent H ((6 * m + 3) ^ (n + 1)) :=
    (hM.pow _).mono (Nat.mul_le_mul (by omega) (by omega))
  have hInner : WithinExponent (H + t + 2) (resultantMatrixBound (n + 1) (sampleEquationDegree n
    d) *
      (2 * (n + 2)) + 1) := by
    have h := (hN.mul ((show WithinExponent 1 2 by decide).mul ((self t).narrow hn))).succ
    exact h.mono (by omega)
  have hDir : WithinExponent (t + 2 * H + 1) (n * sampleFactorBound n d ^ 2 + 1) := by
    have h := (hn'.mul (hD.pow 2)).succ
    exact h.mono (by omega)
  have hShape := hRows.mul (hN.succ.mul (hInner.mul (hD.succ.mul (hDir.mul hD))))
  have hTargets : WithinExponent (L + 2) (m + 2) := by
    exact hm.succ.succ.mono (by omega)
  have hGramDegree : WithinExponent (H + L + 2) (sampleFactorBound n d + sampleTestDegreeBound n d
    + 1) :=
    (hD.add hT).succ.mono (by omega)
  have hTest := hD.succ.add ((hTargets.mul hT.succ).add
    (hTargets.mul (hD.succ.mul (hT.succ.mul hGramDegree))))
  have hTotal := hShape.mul hTest
  have hEq : (samplingProjectionOrdinal m n d).size =
      Fintype.card (SamplingShape m n d × SamplingProjectionAddress m n d) := by
    rw [Fintype.card_congr (samplingProjectionOrdinal m n d).index, Fintype.card_fin]
  rw [hEq, Fintype.card_prod, card_samplingShape, card_samplingProjectionAddress]
  apply hTotal.mono
  omega

private theorem projectionDegree_exponent {n d t L B : ℕ}
    (hn : n + 2 ≤ t) (hd : WithinExponent L d) (hB : WithinExponent L B) :
    let H := (2 * t + L + 4) * (t + 1)
    WithinExponent (24 * H) (samplingProjectionBaseDegree n d B) := by
  dsimp only
  let H := (2 * t + L + 4) * (t + 1)
  obtain ⟨hD, hN⟩ := projectionDimension_exponent hn hd
  have hH : 2 * t + L + 4 ≤ H := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hTwo : WithinExponent 1 2 := le_rfl
  have hT : WithinExponent (H + L) (sampleTestDegreeBound n d) := hD.mul (max_le (one L) hd)
  have hA : WithinExponent (H + t + 1 + L) (sampleBaseDegreeBound n d B) :=
    (hN.mul (((self t).narrow hn).mul (hTwo.mul hB))).mono (by omega)
  have hF := ((hD.add hT).succ).mul (hTwo.mul (hB.add (hd.succ.mul hA)))
  exact hF.mono (by omega)

/-- Every address and every output degree in one projection is bounded by
the same exponent, linear in the prior exponent. -/
theorem samplingProjection_resourceBounds {m n d t L B : ℕ}
    (hn : n + 2 ≤ t) (hm : WithinExponent L m) (hd : WithinExponent L d)
    (hB : WithinExponent L B) :
    let capacity := 24 * ((2 * t + L + 4) * (t + 1))
    WithinExponent capacity (samplingProjectionOrdinal m n d).size ∧
      WithinExponent capacity (samplingProjectionBaseDegree n d B) :=
  ⟨projectionSize_exponent hn hm hd, projectionDegree_exponent hn hd hB⟩

end PolynomialSystems
