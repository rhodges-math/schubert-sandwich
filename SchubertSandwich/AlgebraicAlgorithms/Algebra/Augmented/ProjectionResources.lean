import SchubertSandwich.AlgebraicAlgorithms.Algebra.Augmented.BlockDegree

/-! # Exponent bounds for coefficient sites and sparse projection slots -/

namespace PolynomialSystems

open WithinExponent RelativizedClasses

private theorem sparseSturmSupport_exponent {D L : ℕ} (hD : WithinExponent L D) :
    WithinExponent (L + 2) (sparseSturmSupport D) :=
  ((show WithinExponent 1 2 by decide).mul (self (max 1 L))).narrow
    (sparseSturmSupport_le hD) |>.mono (by omega)

private theorem tarskiAddressExponent_le {n d L : ℕ}
    (hD : WithinExponent L (sampleFactorBound n d))
    (hT : WithinExponent L (sampleTestDegreeBound n d)) :
    samplingTarskiAddressExponent n d ≤ 2 * L + 6 := by
  have hK := sparseSturmSupport_exponent hD
  have hB : WithinExponent (2 * L + 4) (samplingTarskiDegreeBound n d) := by
    apply (hD.add (hK.mul ((show WithinExponent 1 2 by decide).mul hT))).mono
    omega
  unfold samplingTarskiAddressExponent
  rw [Nat.log2_eq_log_two]
  have h := (Nat.log_mono_right hB).trans_eq (Nat.log_pow (by decide : 1 < 2) (2 * L + 4))
  omega

private theorem sturmProjectionSite_exponent {cap L : ℕ} (h : WithinExponent L cap) :
    WithinExponent (13 * L + 6) (sturmProjectionSiteOrdinal cap).size := by
  rw [sturmProjectionSiteOrdinal_size]
  have hTwo : WithinExponent 1 2 := le_rfl
  have h13 : WithinExponent 4 13 := by decide
  exact ((h.pow 8).mul hTwo |>.mul ((h.pow 2).mul (h13.mul ((h.pow 3).mul hTwo)))).mono (by omega)

private theorem sturmColumnGrowth_exponent {cap L : ℕ} (h : WithinExponent L cap) :
    WithinExponent (2 * L + 6) (sturmColumnGrowth cap) := by
  have hTwo : WithinExponent 1 2 := le_rfl
  apply (hTwo.mul (h.succ.succ.mul (hTwo.mul h).succ)).mono
  omega

/-- Increasing the logarithmic input bound costs at most a quadratic increase in the new
exponent. -/
theorem augmentedProjection_resourceBounds {m n d t L B : ℕ}
    (hn : n + 2 ≤ t) (hm : WithinExponent L m) (hd : WithinExponent L d)
    (hB : WithinExponent L B) :
    let A := 24 * ((2 * t + L + 4) * (t + 1))
    let cap := 512 * (A + 2) ^ 2
    WithinExponent cap ((samplingProjectionOrdinal m n d).size + (sparseProjectionOrdinal m
      n d).size) ∧
      WithinExponent cap (samplingAugmentedBaseDegree n d B) := by
  intro A cap
  let H := (2 * t + L + 4) * (t + 1)
  have hH : 2 * t + L + 4 ≤ H := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hA : H + L ≤ A := by dsimp [A]; omega
  obtain ⟨hD₀, _⟩ := projectionDimension_exponent hn hd
  have hD : WithinExponent A (sampleFactorBound n d) := hD₀.mono (by omega)
  have hT : WithinExponent A (sampleTestDegreeBound n d) :=
    (hD₀.mul (max_le (one L) hd)).mono hA
  obtain ⟨hOriginal, hDegree⟩ := samplingProjection_resourceBounds hn hm hd hB
  have hChart : WithinExponent A (samplingShapeOrdinal m n d).size :=
    hOriginal.narrow (Nat.le_mul_of_pos_right _ (by
      change 0 < sampleFactorBound n d + 1 + _
      omega))
  have hTests : WithinExponent (A + 3) (sparseProjectionTestCount m n d) := by
    change WithinExponent (A + 3) (samplingSparseTestOrdinal m n d).size
    rw [samplingSparseTestOrdinal_size]
    exact (hD.succ.add (hm.succ.succ.mono (show L + 2 ≤ A + 2 from by omega))).mono (by omega)
  have hQueries := sparseSturmQueryCount_le hTests hD
  have hArm : WithinExponent (2 * A + 6) (2 ^ samplingTarskiAddressExponent n d) :=
    (show WithinExponent (samplingTarskiAddressExponent n d) (2 ^ samplingTarskiAddressExponent
      n d) from le_rfl)
      |>.mono (tarskiAddressExponent_le hD hT)
  have hCount := hOriginal.add (hChart.mul (hQueries.mul (sturmProjectionSite_exponent hArm)))
  have hBase : WithinExponent A (samplingTestBaseDegree n d B) :=
    hDegree.narrow ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
  have hInput := (sparseSturmSupport_exponent hD).mul ((show WithinExponent 1 2 by
    decide).mul hBase)
  have hNew := ((sturmColumnGrowth_exponent hArm).pow 4).mul hInput
  have hCap : 1 ≤ A + 2 := by omega
  have hMax : max 1 A ≤ A + 2 := by omega
  have hSq : A + 2 ≤ (A + 2) ^ 2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ hCap
  have hQuad : (A + 3 + 2) * (2 * max 1 A) ≤ 6 * (A + 2) ^ 2 := by
    have h : A + 3 + 2 ≤ 3 * (A + 2) := by omega
    calc
      _ ≤ (3 * (A + 2)) * (2 * (A + 2)) := Nat.mul_le_mul h (Nat.mul_le_mul_left _ hMax)
      _ = _ := by ring
  refine ⟨hCount.mono ?_, max_le (hDegree.mono ?_) (hNew.mono ?_)⟩ <;>
    dsimp only [cap] <;> omega

end PolynomialSystems
