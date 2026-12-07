import SchubertSandwich.AlgebraicAlgorithms.Algebra.Augmented.BlockState
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Construction.ColumnWeight
import SchubertSandwich.RealAlgebraicSets.Elimination.BlockCoefficientWidth
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.SparseProducts.Weights
import SchubertSandwich.PolynomialSystems.Elimination.UnivariateMagnitude

/-! # Coefficient weights after a block projection with sparse Sturm columns -/

namespace PolynomialSystems

open MvPolynomial Polynomial RelativizedClasses

/-- The logarithm of the coefficient-width multiplier depends on the shape of the block. -/
abbrev samplingAugmentedWeightExponent (t L : ℕ) : ℕ :=
  512 * (samplingDimensionExponent t L + 1)

private theorem augmentedWeightDimensions {n d t L : ℕ}
    (hn : n + 2 ≤ t) (hd : WithinExponent L d) :
    let H := samplingDimensionExponent t L
    WithinExponent H (sampleFactorBound n d) ∧
      WithinExponent (H + 2) (sparseSturmSupport (sampleFactorBound n d)) ∧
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
  have hTarski : WithinExponent (4 * H + 4) (samplingTarskiDegreeBound n d) :=
    (hF.add (hK.mul (hTwo.mul hTest))).mono (by omega)
  have hAddr : samplingTarskiAddressExponent n d ≤ 4 * H + 6 := by
    unfold samplingTarskiAddressExponent
    rw [Nat.log2_eq_log_two]
    have h := (Nat.log_mono_right hTarski).trans_eq (Nat.log_pow (by decide : 1 < 2) (4 * H + 4))
    omega
  exact ⟨hF, hK, (show WithinExponent (samplingTarskiAddressExponent n d) _ from le_rfl).mono hAddr⟩

private theorem samplingAugmentedColumn_fitsWeight {K : Type*} [CommRing K] [Nontrivial K]
    {m n d t L W : ℕ}
    (D : MagnitudeMeasure K) (g : Fin m → MvPolynomial (Fin n) K) (s : SamplingShape m n d)
    (hd : 1 < d) (hn : n + 2 ≤ t) (hTests : WithinExponent L m) (hD : WithinExponent L d)
    (hGd : ∀ i, (g i).totalDegree ≤ d - 1) (hGm : ∀ i, (D.mvCoefficients (Fin n)).weight
      (g i) ≤ 2 ^ W)
    (query : Fin (sparseSturmQueryCount (sparseProjectionTestCount m n d) (sampleFactorBound n d)))
    (site : SturmProjectionSite (2 ^ samplingTarskiAddressExponent n d)) :
    ScaledExponent W (2 ^ samplingAugmentedWeightExponent t L)
      (D.weight (sturmProjectionColumn (sampleParameterPolynomial g s) (samplingRootSparsePolynomial
        g s query) site)) := by
  let H := samplingDimensionExponent t L
  let F := sampleFactorBound n d
  let B := 2 ^ W
  let A := samplingResultantWeight m n d B
  let Q := 2 ^ (64 * H)
  let V := F ^ 2 + Q
  let N := 2 * sparseSturmSupport F
  let C := V * N
  let cap := 2 ^ samplingTarskiAddressExponent n d
  let p := sampleParameterPolynomial g s
  let tests := fun i => samplingRootTestPolynomial g s ((samplingSparseTestOrdinal m n
    d).index.symm i)
  let u := samplingRootSparsePolynomial g s query
  obtain ⟨hF, hSupport, hCap⟩ := augmentedWeightDimensions hn hD
  have hA := sampleResultantCoefficient_weight_le D g s B hd (Nat.one_le_of_lt (Nat.two_pow_pos
    _)) hGd hGm
  have hProjection : ScaledExponent W Q (samplingProjectionWeight n d A B) :=
    (samplingProjection_scaledExponent (W := W) hn hTests hD).mono
      (samplingProjectionHeightFactor_le hn hD)
  have hp : ScaledExponent W Q (D.polyCoefficients.weight p) :=
    hProjection.narrow ((sampleParameterPolynomial_weight_le D g s A hA).trans
      ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have hTest (j : SamplingRootTest m n d) :
      ScaledExponent W V (D.polyCoefficients.weight (samplingRootTestPolynomial g s j)) := by
    rcases j with j | j
    · have hDerivative : WithinExponent (F ^ 2) (2 ^ (p.natDegree * j.val)) := by
        rw [pow_two F]
        exact Nat.pow_le_pow_right (by decide)
          (Nat.mul_le_mul (sampleParameterPolynomial_degree_le g s) (Nat.le_of_lt_succ j.isLt))
      exact ((ScaledExponent.ofWithin hDerivative).mul hp).narrow
        (D.polyWeight_iterate_derivative_le p j.val)
    · exact (hProjection.mono (Nat.le_add_left Q (F ^ 2))).narrow
        ((samplingTestPolynomial_weight_le D g s A B hA hGm j).trans (Nat.le_add_right _ _))
  have hN : 0 < N := by
    unfold N sparseSturmSupport
    exact Nat.mul_pos (by decide) (Nat.mul_pos (by decide) ((by decide : 0 < 1).trans_le
      (le_max_left _ _)))
  have hpW : ScaledExponent W C (D.polyCoefficients.weight p) :=
    hp.mono ((Nat.le_add_left Q (F ^ 2)).trans (Nat.le_mul_of_pos_right _ hN))
  have hU : ScaledExponent W C (D.polyCoefficients.weight u) := by
    have hBase : ScaledExponent W V (2 ^ ((W + 1) * V)) := le_rfl
    exact (hBase.pow N).narrow
      (sparseSturmPolynomial_weight_le D tests (sparseSturmQueryAt _ _ query) _
        (Nat.one_le_of_lt (Nat.two_pow_pos _)) (fun j => hTest _))
  have hTarski := samplingTarskiDegreeBound_lt n d
  have hpd : p.natDegree < cap :=
    (sampleParameterPolynomial_degree_le g s).trans_lt ((Nat.le_add_right _ _).trans_lt hTarski)
  have hud : u.natDegree < cap :=
    (sparseSturmPolynomial_degree_le tests (sparseSturmQueryAt _ _ query)
      (fun j => samplingRootTestPolynomial_degree_le g s _)).trans_lt ((Nat.le_add_left _
        _).trans_lt hTarski)
  have hColumn := sturmProjectionColumn_weight_le D p u hpW hU hpd hud site
  have hQ : WithinExponent (64 * H) Q := le_rfl
  have hV : WithinExponent (64 * H + 1) V := ((hF.pow 2).add hQ).mono (by omega)
  have hTwo : WithinExponent 1 2 := le_rfl
  have hSlots : WithinExponent (H + 3) N := (hTwo.mul hSupport).mono (by omega)
  have hC : WithinExponent (65 * H + 4) C := (hV.mul hSlots).mono (by omega)
  have hEight : WithinExponent 3 8 := le_rfl
  have hFactor : WithinExponent (samplingAugmentedWeightExponent t L)
      ((C + 1) * (8 * (cap + 2)) ^ 18) := by
    have h := hC.succ.mul ((hEight.mul hCap.succ.succ).pow 18)
    apply h.mono
    change _ ≤ 512 * (H + 1)
    omega
  apply hColumn.mono
  calc
    _ ≤ ((W + 1) * (C + 1)) * (8 * (cap + 2)) ^ 18 := by
      apply Nat.mul_le_mul_right
      rw [Nat.mul_add (W + 1) C 1, Nat.mul_one]
      omega
    _ = (W + 1) * ((C + 1) * (8 * (cap + 2)) ^ 18) := Nat.mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hFactor

/-- Appending the sparse Sturm columns preserves a shape-only coefficient-width multiplier. -/
theorem BlockState.eliminateLastAugmented_fitsWeight {blocks : List RealBlock} {block : RealBlock}
    (S : BlockState (blocks ++ [block])) (d : ℕ) (hd : 1 < d) (he : Even d)
    (hDeg : ∀ i, (S.polynomial i).totalDegree ≤ d - 1)
    {s L W : ℕ} (hn : block.2 + 2 ≤ s) (hTests : WithinExponent L S.tests)
    (hD : WithinExponent L d) (hW : S.FitsWeight W) :
    (S.eliminateLastAugmented d hd he hDeg).FitsWeight ((W + 1) * 2 ^
      samplingAugmentedWeightExponent s L) := by
  let e := prefixBlockEquiv blocks block
  let G := fun j => splitBlockPolynomial e (S.polynomial j)
  let D := intMagnitudeMeasure.mvCoefficients (Fin (quantifiedVariableCount blocks + 1))
  have hGm (j : Fin S.tests) : (D.mvCoefficients (Fin block.2)).weight (G j) ≤ 2 ^ W :=
    (intMagnitudeMeasure.splitBlockPolynomial_weight_le e _).trans (hW j)
  have hGd (j : Fin S.tests) : (G j).totalDegree ≤ d - 1 :=
    (splitBlockPolynomial_totalDegree_le e _).trans (hDeg j)
  let base := S.eliminateLast d hd he hDeg
  let extra := projectedSturmFamily e S.polynomial d
  intro i
  change WithinExponent ((W + 1) * 2 ^ samplingAugmentedWeightExponent s L)
    (D.weight ((base.appendTests extra).polynomial i))
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [BlockState.appendTests_original]
    have hOld : 64 * samplingDimensionExponent s L ≤ samplingAugmentedWeightExponent s L := by
      change 64 * samplingDimensionExponent s L ≤ 512 * (samplingDimensionExponent s L + 1)
      omega
    exact WithinExponent.mono (S.eliminateLast_fitsWeight d hd he hDeg hn hTests hD hW j)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hOld))
  · intro j
    rw [BlockState.appendTests_extra]
    let a := (sparseProjectionOrdinal S.tests block.2 d).index.symm j
    change ScaledExponent W (2 ^ samplingAugmentedWeightExponent s L)
      (D.weight (sturmProjectionColumn (sampleParameterPolynomial G a.1)
        (samplingRootSparsePolynomial G a.1 a.2.1) a.2.2))
    exact samplingAugmentedColumn_fitsWeight D G a.1 hd hn hTests hD hGd hGm a.2.1 a.2.2

end PolynomialSystems
