import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Capacity.Sampling
import SchubertSandwich.PolynomialSystems.Elimination.ProjectionResourceBounds

/-! # Shape exponents for the common radix and signed interpolation word -/

namespace PolynomialSystems

open RelativizedClasses

private theorem samplingTagCapacity_exponent {n d t L : ℕ} (hn : n + 2 ≤ t) (hd : WithinExponent
    L d) :
    let H := samplingDimensionExponent t L
    WithinExponent (4 * H + 6) (2 ^ samplingTarskiAddressExponent n d) := by
  intro H
  have hH : L ≤ H := (Nat.le_add_left L (2 * t)).trans
    ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos t)))
  have hF : WithinExponent H (sampleFactorBound n d) := (projectionDimension_exponent hn hd).1
  have hTwo : WithinExponent 1 2 := le_rfl
  have hK : WithinExponent (H + 2) (sparseSturmSupport (sampleFactorBound n d)) :=
    ((hTwo.mul (WithinExponent.self (max 1 H))).narrow (sparseSturmSupport_le hF)).mono (by omega)
  have hTest : WithinExponent (2 * H) (sampleTestDegreeBound n d) :=
    (hF.mul (max_le (WithinExponent.one H) (hd.mono hH))).mono (by omega)
  have hB : WithinExponent (4 * H + 4) (samplingTarskiDegreeBound n d) :=
    (hF.add (hK.mul (hTwo.mul hTest))).mono (by omega)
  have hL : samplingTarskiAddressExponent n d ≤ 4 * H + 6 := by
    unfold samplingTarskiAddressExponent
    rw [Nat.log2_eq_log_two]
    have h := (Nat.log_mono_right hB).trans_eq (Nat.log_pow (by decide : 1 < 2) (4 * H + 4))
    omega
  exact Nat.pow_le_pow_right (by decide) hL

/-- The register count, determinant degree and coefficient height have
explicit singly exponential budgets before the final radix grid is chosen. -/
theorem samplingSturmColumnBudgets {m n d t L B W V : ℕ}
    (hn : n + 2 ≤ t) (hm : WithinExponent L m) (hd : WithinExponent L d)
    (hB : WithinExponent L B) (hW : WithinExponent V (W + 1)) :
    let H := samplingDimensionExponent t L
    let cap := 2 ^ samplingTarskiAddressExponent n d
    let I := samplingSturmInputDegree n d B
    let J := samplingSturmInputWeight t L W
    WithinExponent (4 * H + 10) (sturmColumnPrefixCount cap) ∧
      WithinExponent (69 * H + 122) ((sturmColumnOrderBudget cap + 1) * sturmColumnDegreeBudget
        cap I) ∧
      WithinExponent (V + 137 * H + 203) (sturmColumnWeightBudget cap J) := by
  intro H cap I J
  have hCap : WithinExponent (4 * H + 6) cap := samplingTagCapacity_exponent hn hd
  have hTwo : WithinExponent 1 2 := le_rfl
  have hEight : WithinExponent 3 8 := le_rfl
  have hF : WithinExponent H (sampleFactorBound n d) := (projectionDimension_exponent hn hd).1
  have hK : WithinExponent (H + 2) (sparseSturmSupport (sampleFactorBound n d)) :=
    ((hTwo.mul (WithinExponent.self (max 1 H))).narrow (sparseSturmSupport_le hF)).mono (by omega)
  have hProj : WithinExponent (24 * H) (samplingProjectionBaseDegree n d B) :=
    (samplingProjection_resourceBounds hn hm hd hB).2
  have hTest : WithinExponent (24 * H) (samplingTestBaseDegree n d B) :=
    hProj.narrow ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have hI : WithinExponent (25 * H + 3) I := (hK.mul (hTwo.mul hTest)).mono (by omega)
  have hJ : WithinExponent (V + 65 * H + 4) J :=
    (hW.mul (show WithinExponent (65 * H + 4) (2 ^ (65 * H + 4)) from le_rfl)).mono (by omega)
  have hT : WithinExponent (4 * H + 11) (sturmColumnFrameScale cap) :=
    (hEight.mul hCap.succ.succ).mono (by omega)
  have hOrder : WithinExponent (4 * H + 9) (sturmColumnOrderBudget cap + 1) :=
    (hTwo.mul hCap).succ.succ.mono (by omega)
  exact ⟨(hEight.mul hCap.succ).mono (by omega), (hOrder.mul (hI.mul (hT.pow 10))).mono (by omega),
    (hJ.succ.mul (hT.pow 18)).mono (by omega)⟩

/-- Choosing the common radix and register exponent with these margins
certifies every arithmetic branch at the same shape. -/
theorem samplingSturmColumn_precision {m n d t L B W V vars q base a : ℕ}
    (hn : n + 2 ≤ t) (hm : WithinExponent L m) (hd : WithinExponent L d) (hB : WithinExponent L B)
    (hW : WithinExponent V (W + 1))
    (hBase : 2 ^ (128 * (samplingDimensionExponent t L + 2)) ≤ base)
    (hAddress : V + 512 * (samplingDimensionExponent t L + 1) ≤ a)
    (hGrid : WithinExponent a (base ^ (vars + 1))) (hq : 6 * a + 9 ≤ q) :
    SturmColumnPrecisionBounds q base vars (2 ^ samplingTarskiAddressExponent n d)
      (samplingSturmInputDegree n d B) (samplingSturmInputWeight t L W) a := by
  let H := samplingDimensionExponent t L
  have hr : 1 < base := (Nat.one_lt_pow (by omega : 128 * (H + 2) ≠ 0) (by decide : 1 <
    (2 : ℕ))).trans_le hBase
  obtain ⟨hCount, hDegree, hWeight⟩ := samplingSturmColumnBudgets hn hm hd hB hW
  refine ⟨hr, hDegree.trans_lt ((Nat.pow_lt_pow_right (by decide) ?_).trans_le hBase),
    hCount.mono ?_, hWeight.mono ?_, hGrid, hq⟩
  · change 69 * H + 122 < 128 * (H + 2)
    omega
  · change V + 512 * (H + 1) ≤ a at hAddress
    change 4 * H + 10 ≤ a
    omega
  · have h : 137 * H + 203 ≤ 512 * (H + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (by decide)) (by decide)
    change V + 137 * H + 203 ≤ a
    rw [Nat.add_assoc]
    exact (Nat.add_le_add_left h V).trans hAddress

end PolynomialSystems
