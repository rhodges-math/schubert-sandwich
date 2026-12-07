import SchubertSandwich.AlgebraicAlgorithms.Sampling.Moments.SylvesterGramPencilBankRetained
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.DeterminantSize

/-! # Resource bounds for the characteristic pencil and its determinant -/

namespace RelativizedClasses

open PolynomialSystems WithinExponent PolynomialSystems.Berkowitz

private theorem pencilSub_width_le (q : ℕ) :
    WithinExponent (3 * q + 4) (densePolynomialLinearOp q true).width := by
  let N := 2 ^ q
  have hN : WithinExponent q N := le_rfl
  have hW := hN.mul hN
  have hLit := (show WithinExponent 1 2 from le_rfl).mul hW
  have hSub := hN.mul (show WithinExponent (2 * q + 4) (wordSubtractSchedule q).width
    from subtractWidth_le q)
  change max (max (2 * (N * N)) (N * (wordSubtractSchedule q).width)) (N * N) ≤ _
  exact max_le (max_le (hLit.mono (by omega)) (hSub.mono (by omega))) (hW.mono (by omega))

private theorem pencilSub_depth (q : ℕ) : (densePolynomialLinearOp q true).depth = 2 * q + 12 := by
  change (0 + (1 + (wordSubtractSchedule q).depth)) + (1 + 0) = _
  rw [wordSubtractSchedule_depth]
  omega

private theorem pencilBlocks_width_le (q : ℕ) :
    WithinExponent (10 * q + 6) (2 ^ q * (densePolynomialLinearOp q true).width) := by
  let N := 2 ^ q
  exact ((show WithinExponent q N from le_rfl).mul (pencilSub_width_le q)).mono (by omega)

/-- The pencil and determinant add at most cubic depth in the address parameter. -/
theorem gramPencilDeterminant_depth_le (source : LayerSchedule) (q n base count width offset
    stride : ℕ) :
    (gramPencilDeterminant source q n base count width offset stride).depth ≤
      source.depth + 272 * (q + 1) ^ 3 := by
  change (source.depth + (1 + (densePolynomialLinearOp q true).depth)) +
    (1 + (polynomialDeterminantSchedule q n count width).depth) ≤ _
  rw [pencilSub_depth]
  have h := polynomialDeterminantSchedule_depth_le q n count width
  have hExtra : 2 * q + 14 ≤ 16 * (q + 1) ^ 3 := by
    nlinarith [Nat.zero_le (q ^ 2), Nat.zero_le (q ^ 3)]
  omega

end RelativizedClasses
