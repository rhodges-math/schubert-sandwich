import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.EndpointAddress.Columns
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.EndpointAddress.Start
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedTruth.Packed

/-! # The augmented sign row supplies every numerical terminal endpoint port -/

namespace PolynomialSystems

open RelativizedClasses MvPolynomial Polynomial

variable {blocks : List RealBlock} {block : RealBlock}

/-- A query's physical sign block has the start column computed by the directory. -/
theorem BlockState.sturmProjectionSignAt_queryStart (S : BlockState (blocks ++ [block]))
    (base : Fin (quantifiedVariableCount blocks + 1) → ℝ)
    {d : ℕ} (hd : 1 < d) (he : Even d)
    (hDegree : ∀ i, (S.polynomial i).totalDegree ≤ d - 1)
    (read : ℕ → Bool) (rowStart : ℕ)
    (hRead : ∀ bit : Fin (1 + 2 * (S.eliminateLastAugmented d hd he hDegree).tests),
      read (rowStart + bit.val) =
        qeRetainedRowBits ((S.eliminateLastAugmented d hd he hDegree).signVector base) bit)
    (s : SamplingShape S.tests block.2 d)
    (query : Fin (sparseSturmQueryCount (sparseProjectionTestCount S.tests block.2 d)
      (sampleFactorBound block.2 d))) (site : SturmProjectionSite (2 ^ samplingTarskiAddressExponent
        block.2 d)) :
    let G := fun j => splitBlockPolynomial (prefixBlockEquiv blocks block) (S.polynomial j)
    let chart := ((samplingShapeOrdinal S.tests block.2 d).index s).val
    let start := samplingAugmentedSturmStart S.tests block.2 d chart query.val
    SturmProjectionSignAt read rowStart (start +
      ((sturmProjectionSiteOrdinal (2 ^ samplingTarskiAddressExponent block.2 d)).index site).val)
      (SignType.sign (samplingBaseEval base
        (sturmProjectionColumn (sampleParameterPolynomial G s) (samplingRootSparsePolynomial G s
          query) site))) := by
  intro G chart start
  rw [show start + ((sturmProjectionSiteOrdinal (2 ^ samplingTarskiAddressExponent block.2
    d)).index site).val =
    (samplingAugmentedSturmIndex s query site).val from (samplingAugmentedSturmIndex_address s
      query site).symm]
  exact S.sturmProjectionSignAt_appended base hd he hDegree read rowStart hRead s query site

/-- Every speculative terminal arm has the exact projection signs for its preprocessing key. -/
theorem BlockState.sturmEndpointSignInput_appended (S : BlockState (blocks ++ [block]))
    (base : Fin (quantifiedVariableCount blocks + 1) → ℝ)
    {d : ℕ} (hd : 1 < d) (he : Even d)
    (hDegree : ∀ i, (S.polynomial i).totalDegree ≤ d - 1)
    (read : ℕ → Bool) (rowStart : ℕ)
    (hRead : ∀ bit : Fin (1 + 2 * (S.eliminateLastAugmented d hd he hDegree).tests),
      read (rowStart + bit.val) =
        qeRetainedRowBits ((S.eliminateLastAugmented d hd he hDegree).signVector base) bit)
    (s : SamplingShape S.tests block.2 d)
    (query : Fin (sparseSturmQueryCount (sparseProjectionTestCount S.tests block.2 d)
      (sampleFactorBound block.2 d))) :
    let e := samplingTarskiAddressExponent block.2 d
    let G := fun j => splitBlockPolynomial (prefixBlockEquiv blocks block) (S.polynomial j)
    let p := sampleParameterPolynomial G s
    let g := samplingRootSparsePolynomial G s query
    let a := SymbolicSturmRow.ofPolynomial p
    let b := SymbolicSturmRow.ofPolynomial g
    let chart := ((samplingShapeOrdinal S.tests block.2 d).index s).val
    let start := samplingAugmentedSturmStart S.tests block.2 d chart query.val
    ∀ (key : SturmPreprocessKey e) (arm : Fin (2 ^ (e + e))),
      SturmEndpointSignReads (samplingBaseEval base) (a.tarskiFirst b key.1.tags)
        (a.tarskiSecond b key.1.tags) (arm.val / 2 ^ e) (arm.val % 2 ^ e) (2 ^ e)
        (sturmEndpointAddressColumns e start (sturmPreprocessKeyAddress key).val arm.val) read
          rowStart := by
  intro e G p g a b chart start key arm
  let N := 2 ^ e
  let i := arm.cast (show 2 ^ (e + e) = N * N from pow_add 2 e e)
  let m : Fin N := ⟨i.val / N, (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos e)).mpr i.isLt⟩
  let n : Fin N := ⟨i.val % N, Nat.mod_lt _ (Nat.two_pow_pos e)⟩
  let column (site : SturmProjectionSite N) := start + ((sturmProjectionSiteOrdinal N).index
    site).val
  have hColumn : sturmEndpointAddressColumns e start (sturmPreprocessKeyAddress key).val arm.val =
    augmentedSturmEndpointColumns (Nat.two_pow_pos e) column key.1 m n :=
    sturmEndpointAddressColumns_at start key arm
  rw [hColumn]
  exact augmentedSturmEndpointColumns_input (Nat.two_pow_pos e) (samplingBaseEval base) p g
    column key.1 m n read
    (fun site => S.sturmProjectionSignAt_queryStart base hd he hDegree read rowStart hRead
      s query site)

end PolynomialSystems
