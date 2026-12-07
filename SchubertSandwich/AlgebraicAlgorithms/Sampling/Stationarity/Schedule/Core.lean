import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.Schedule.CoefficientStages

/-! # Resources of the composed stationarity schedule -/

namespace RelativizedClasses

open PolynomialSystems WithinExponent

private theorem stationaritySquaresWorker_depth (q slots : ℕ) :
    (stationaritySquaresWorker q slots).depth =
      q * (7 + 2 * (q * (2 * q + 9))) + q * (2 * q + 11) + 2 :=
  gramPolynomialProduct_depth q 0 0

private theorem stationaritySquaresWorker_width {q slots : ℕ} (hRows : slots + 1 ≤ 2 ^ q) :
    WithinExponent (9 * q + 4) (stationaritySquaresWorker q slots).width := by
  let N := 2 ^ q
  let P := stationarityGradientPrefix q
  let X := P * (densePolynomialProductBank q q).width
  let Y := N * (densePolynomialSumBank q q).width
  have hM := gramPolynomialProduct_width q 0 0
  change max (max (2 * (P * P)) X) Y ≤ _ at hM
  have hN : WithinExponent q N := le_rfl
  have hR : WithinExponent q (slots + 1) := hRows
  have hInput := (hR.mul (hN.mul hN)).mono (show q + (q + q) ≤ 9 * q + 4 by omega)
  have hX := (le_max_right (2 * (P * P)) X).trans ((le_max_left _ Y).trans hM)
  have hY := (le_max_right (max (2 * (P * P)) X) Y).trans hM
  change max (max ((slots + 1) * P) X) Y ≤ _
  exact max_le (max_le hInput hX) hY

end RelativizedClasses
