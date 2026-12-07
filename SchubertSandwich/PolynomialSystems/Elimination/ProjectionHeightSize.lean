import SchubertSandwich.PolynomialSystems.Elimination.ProjectionMagnitudeExponent

/-! # Exponential bound on the coefficient-width multiplier -/

namespace PolynomialSystems

open WithinExponent

private theorem lineHeight_exponent {n t L H : ℕ} (hn : n + 2 ≤ t)
    (hH : 2 * t + L + 4 ≤ H) :
    WithinExponent (4 * H) (samplingLineHeightFactor n t L) := by
  have hNat (j : ℕ) (hj : j ≤ H) : WithinExponent H j := (self H).narrow hj
  have hM := ((hNat t (by omega)).add ((hNat (L + 4) (by omega)).mul (hNat (n + 1) (by
    omega)))).succ
  have hLine := ((hNat 3 (by omega)).add hM).succ
  exact hLine.mono (by omega)

private theorem stationarityHeight_exponent {n t L H : ℕ} (hn : n + 2 ≤ t)
    (hH : 2 * t + L + 4 ≤ H) :
    WithinExponent (10 * H) (stationarityHeightFactor n t L) := by
  have hNat (j : ℕ) (hj : j ≤ H) : WithinExponent H j := (self H).narrow hj
  have hT := hNat t (by omega)
  have hL := hNat L (by omega)
  have hN := hNat (n + 2) (by omega)
  have hR := lineHeight_exponent hn hH
  have hD : WithinExponent (8 * H) ((t + (L + samplingLineHeightFactor n t L) * 2) * (n + 2)) := by
    have h := (hT.add ((hL.add hR).mul (show WithinExponent 1 2 by decide))).mul hN
    exact h.mono (by omega)
  have hQ := hT.add (hR.mul (show WithinExponent 1 2 by decide))
  have h := (((hT.mul hN).add hD).add hQ).succ
  exact h.mono (by omega)

private theorem resultantHeight_exponent {n d t L : ℕ} (hn : n + 2 ≤ t) (hd : WithinExponent L d) :
    WithinExponent (18 * samplingDimensionExponent t L) (samplingResultantHeightFactor n d t L) :=
      by
  let H := samplingDimensionExponent t L
  have hH : 2 * t + L + 4 ≤ H := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hNat (j : ℕ) (hj : j ≤ H) : WithinExponent H j := (self H).narrow hj
  have hT := hNat t (by omega)
  have hL := hNat L (by omega)
  have hS := stationarityHeight_exponent hn hH
  have hN : WithinExponent H (resultantMatrixBound (n + 1) (sampleEquationDegree n d)) :=
    (projectionDimension_exponent hn hd).2
  have hOne := WithinExponent.one H
  have hEntry := hT.add (((hOne.add hL).add hT).add (((hOne.add hS).add hT).succ))
  have h := ((self H).mul hN).add (hEntry.mul hN)
  exact h.mono (by omega)

private theorem testHeight_exponent {n d t L : ℕ} (hn : n + 2 ≤ t) (hd : WithinExponent L d) :
    WithinExponent (32 * samplingDimensionExponent t L) (samplingTestHeightFactor n d t L) := by
  let H := samplingDimensionExponent t L
  have hH : 2 * t + L + 4 ≤ H := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hNat (j : ℕ) (hj : j ≤ H) : WithinExponent H j := (self H).narrow hj
  have hT := hNat t (by omega)
  have hN := hNat n (by omega)
  have hF : WithinExponent H (sampleFactorBound n d) := (projectionDimension_exponent hn hd).1
  have hDirection := (((hT.add ((self H).mul (show WithinExponent 1 2 by decide))).succ).mul
    hN).mul hF
  have hResult : WithinExponent (18 * H) (samplingResultantHeightFactor n d t L) :=
    resultantHeight_exponent hn hd
  have hDir : WithinExponent (5 * H) (samplingDirectionHeightFactor n d t L) :=
    hDirection.mono (by omega)
  have hBase : WithinExponent (19 * H)
      (samplingResultantHeightFactor n d t L + samplingDirectionHeightFactor n d t L) :=
    (hResult.add hDir).mono (by omega)
  have hU : WithinExponent (24 * H) (samplingCoordinateHeightFactor n d t L) := by
    have h := ((self H).succ.add (hF.add hBase)).succ
    exact h.mono (by omega)
  have h := ((hF.add hBase).add
    ((hU.add ((WithinExponent.one H).add (hU.mul (hd.mono (by omega : L ≤ H))))).succ)).succ
  exact h.mono (by omega)

/-- The number of coefficient bits may increase by only a singly exponential
shape factor in one block projection. -/
theorem samplingProjectionHeightFactor_le {n d t L : ℕ} (hn : n + 2 ≤ t) (hd : WithinExponent L d) :
    WithinExponent (64 * samplingDimensionExponent t L) (samplingProjectionHeightFactor n d t L)
      := by
  let H := samplingDimensionExponent t L
  have hH : 2 * t + L + 4 ≤ H := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hL : WithinExponent H L := (self H).narrow (by omega)
  have hh : L ≤ H := by omega
  have hI := ((self H).add hL).succ
  have hF : WithinExponent H (sampleFactorBound n d) := (projectionDimension_exponent hn hd).1
  have hB : WithinExponent (H + H) (sampleTestDegreeBound n d) := hF.mul (max_le (one H) (hd.mono
    hh))
  have hC := hF.add hB
  have hT := testHeight_exponent hn hd
  have hColumn := (hI.add (hT.mul (show WithinExponent 1 2 by decide))).succ
  have h := (hT.add ((hI.mul hC).add (hColumn.mul hC))).succ
  exact h.mono (by omega)

end PolynomialSystems
