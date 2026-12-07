import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Capacity.Core
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Augmented.BlockDegree
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Augmented.BlockWeight

/-! # Initial weight and degree estimates for the chart and sparse moment inputs -/

namespace PolynomialSystems

open MvPolynomial Polynomial RelativizedClasses

/-- The logarithmic weight before the guarded preprocessing computations. -/
abbrev samplingSturmInputWeight (t L W : ℕ) : ℕ :=
  (W + 1) * 2 ^ (65 * samplingDimensionExponent t L + 4)

/-- A chart and its sparse moment have uniform degree and weight bounds before
specialization and before either common-factor calculation. -/
theorem samplingSturmInputs_bounds {K : Type*} [CommRing K] [Nontrivial K] {m n d t L B W : ℕ}
    (D : DegreeMeasure K) (M : MagnitudeMeasure K)
    (g : Fin m → MvPolynomial (Fin n) K) (s : SamplingShape m n d)
    (query : Fin (sparseSturmQueryCount (sparseProjectionTestCount m n d) (sampleFactorBound n d)))
    (hd : 1 < d) (hn : n + 2 ≤ t) (hm : WithinExponent L m) (hD : WithinExponent L d)
    (hGd : ∀ i, (g i).totalDegree ≤ d - 1) (hGd' : ∀ i, D.mvCoeffDegree (g i) ≤ B)
    (hGm : ∀ i, (M.mvCoefficients (Fin n)).weight (g i) ≤ 2 ^ W) :
    let p := sampleParameterPolynomial g s
    let r := samplingRootSparsePolynomial g s query
    let cap := 2 ^ samplingTarskiAddressExponent n d
    let degree := samplingSturmInputDegree n d B
    let weight := samplingSturmInputWeight t L W
    p.natDegree < cap ∧ r.natDegree < cap ∧ D.polyCoeffDegree p ≤ degree ∧ D.polyCoeffDegree r
      ≤ degree ∧
      M.polyCoefficients.weight p ≤ 2 ^ weight ∧ M.polyCoefficients.weight r ≤ 2 ^ weight := by
  intro p r cap degree weight
  let H := samplingDimensionExponent t L
  let F := sampleFactorBound n d
  let A := samplingResultantWeight m n d (2 ^ W)
  let Q := 2 ^ (64 * H)
  let V := F ^ 2 + Q
  let N := 2 * sparseSturmSupport F
  let C := V * N
  let tests := fun i => samplingRootTestPolynomial g s ((samplingSparseTestOrdinal m n
    d).index.symm i)
  have hF : WithinExponent H F := (projectionDimension_exponent hn hD).1
  have hN : 0 < N := by
    unfold N sparseSturmSupport
    exact Nat.mul_pos (by decide) (Nat.mul_pos (by decide) ((by decide : 0 < 1).trans_le
      (le_max_left _ _)))
  have hTarski := samplingTarskiDegreeBound_lt n d
  have hpd : p.natDegree < cap :=
    (sampleParameterPolynomial_degree_le g s).trans_lt ((Nat.le_add_right _ _).trans_lt hTarski)
  have hrd : r.natDegree < cap :=
    (sparseSturmPolynomial_degree_le tests (sparseSturmQueryAt _ _ query)
      (fun _ => samplingRootTestPolynomial_degree_le g s _)).trans_lt ((Nat.le_add_left _
        _).trans_lt hTarski)
  have hpB : D.polyCoeffDegree p ≤ degree := by
    apply (sampleParameterPolynomial_baseDegree_le D g s B hGd').trans
    have hBase : sampleBaseDegreeBound n d B ≤ samplingTestBaseDegree n d B :=
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _)
    have hs : 0 < sparseSturmSupport F := by unfold N at hN; omega
    exact hBase.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (Nat.le_mul_of_pos_left
      _ hs))
  have hrB : D.polyCoeffDegree r ≤ degree :=
    samplingRootSparse_baseDegree_le D g s B hGd' query
  have hA := sampleResultantCoefficient_weight_le M g s (2 ^ W) hd (Nat.two_pow_pos _) hGd hGm
  have hProjection : ScaledExponent W Q (samplingProjectionWeight n d A (2 ^ W)) :=
    (samplingProjection_scaledExponent (W := W) hn hm hD).mono (samplingProjectionHeightFactor_le
      hn hD)
  have hpW : ScaledExponent W Q (M.polyCoefficients.weight p) :=
    hProjection.narrow ((sampleParameterPolynomial_weight_le M g s A hA).trans
      ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)).trans
        ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))))
  have hTest (j : SamplingRootTest m n d) :
      ScaledExponent W V (M.polyCoefficients.weight (samplingRootTestPolynomial g s j)) := by
    rcases j with j | j
    · have hDerivative : WithinExponent (F ^ 2) (2 ^ (p.natDegree * j.val)) := by
        rw [pow_two F]
        exact Nat.pow_le_pow_right (by decide)
          (Nat.mul_le_mul (sampleParameterPolynomial_degree_le g s) (Nat.le_of_lt_succ j.isLt))
      exact ((ScaledExponent.ofWithin hDerivative).mul hpW).narrow
        (M.polyWeight_iterate_derivative_le p j.val)
    · exact (hProjection.mono (Nat.le_add_left Q (F ^ 2))).narrow
        ((samplingTestPolynomial_weight_le M g s A (2 ^ W) hA hGm j).trans (Nat.le_add_right _ _))
  have hPW : ScaledExponent W C (M.polyCoefficients.weight p) :=
    hpW.mono ((Nat.le_add_left Q (F ^ 2)).trans (Nat.le_mul_of_pos_right _ hN))
  have hRW : ScaledExponent W C (M.polyCoefficients.weight r) := by
    have hBase : ScaledExponent W V (2 ^ ((W + 1) * V)) := le_rfl
    exact (hBase.pow N).narrow
      (sparseSturmPolynomial_weight_le M tests (sparseSturmQueryAt _ _ query) _
        (Nat.one_le_of_lt (Nat.two_pow_pos _)) (fun _ => hTest _))
  have hQ : WithinExponent (64 * H) Q := le_rfl
  have hV : WithinExponent (64 * H + 1) V := ((hF.pow 2).add hQ).mono (by omega)
  have hTwo : WithinExponent 1 2 := le_rfl
  have hSupport : WithinExponent (H + 2) (sparseSturmSupport F) :=
    (hTwo.mul (WithinExponent.self (max 1 H))).narrow (sparseSturmSupport_le hF) |>.mono (by omega)
  have hSlots : WithinExponent (H + 3) N := (hTwo.mul hSupport).mono (by omega)
  have hC : WithinExponent (65 * H + 4) C := (hV.mul hSlots).mono (by omega)
  exact ⟨hpd, hrd, hpB, hrB, hPW.mono hC, hRW.mono hC⟩

/-- The chart and sparse moment therefore supply all intermediate rows at once. -/
theorem samplingSturmColumnStages {vars m n d t L B W : ℕ}
    (g : Fin m → MvPolynomial (Fin n) (MvPolynomial (Fin vars) ℤ)) (s : SamplingShape m n d)
    (query : Fin (sparseSturmQueryCount (sparseProjectionTestCount m n d) (sampleFactorBound n d)))
    (tags : BoundedTarskiTags (2 ^ samplingTarskiAddressExponent n d))
    (hd : 1 < d) (hn : n + 2 ≤ t) (hm : WithinExponent L m) (hD : WithinExponent L d)
    (hGd : ∀ i, (g i).totalDegree ≤ d - 1)
    (hGd' : ∀ i, (mvTotalDegreeMeasure (Fin vars) ℤ).mvCoeffDegree (g i) ≤ B)
    (hGm : ∀ i, ((intMagnitudeMeasure.mvCoefficients (Fin vars)).mvCoefficients (Fin n)).weight
      (g i) ≤ 2 ^ W) :
    SturmColumnStages (mvTotalDegreeMeasure (Fin vars) ℤ) (intMagnitudeMeasure.mvCoefficients
      (Fin vars))
      (sampleParameterPolynomial g s) (samplingRootSparsePolynomial g s query) tags
      (samplingSturmInputDegree n d B) (samplingSturmInputWeight t L W) := by
  obtain ⟨hp, hr, hpB, hrB, hpW, hrW⟩ :=
    samplingSturmInputs_bounds (mvTotalDegreeMeasure (Fin vars) ℤ)
      (intMagnitudeMeasure.mvCoefficients (Fin vars))
      g s query hd hn hm hD hGd hGd' hGm
  exact SturmColumnStages.ofDegreeWeight _ _ _ _ tags hp hr hpB hrB hpW hrW

end PolynomialSystems
