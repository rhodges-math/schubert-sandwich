import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.EndpointAddress.Input
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.EndpointAddress.Fits

/-! # The guarded endpoint circuit reads the preprocessing branch -/

namespace PolynomialSystems

open RelativizedClasses MvPolynomial Polynomial

variable {blocks : List RealBlock} {block : RealBlock}

/-- At a nonzero parameter, the preprocessing key has both bounded terminal rows and exact signs. -/
theorem BlockState.sturmSelectedEndpointPorts_appended (S : BlockState (blocks ++ [block]))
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
    let f := samplingBaseEval base
    let a := SymbolicSturmRow.ofPolynomial p
    let b := SymbolicSturmRow.ofPolynomial g
    let tags := SymbolicSturmRow.tarskiTags (p.map f) (g.map f)
    let left := a.tarskiFirst b tags
    let right := a.tarskiSecond b tags
    let chart := ((samplingShapeOrdinal S.tests block.2 d).index s).val
    let start := samplingAugmentedSturmStart S.tests block.2 d chart query.val
    ∀ hp : p.map f ≠ 0,
      let key := sturmPreprocessKeyOfTags (p.map f) (g.map f) (samplingTarskiTags_fit f G s
        query hp)
      ((left.specialize f).natDegree < 2 ^ e ∧ (right.specialize f).natDegree < 2 ^ e) ∧
        ∀ arm : Fin (2 ^ (e + e)),
          SturmEndpointSignReads f left right (arm.val / 2 ^ e) (arm.val % 2 ^ e) (2 ^ e)
            (sturmEndpointAddressColumns e start (sturmPreprocessKeyAddress key).val arm.val)
              read rowStart := by
  intro e G p g f a b tags left right chart start hp key
  let hFit := samplingTarskiTags_fit f G s query hp
  refine ⟨SymbolicSturmRow.tarskiEndpointDegrees_fit f p g (Nat.two_pow_pos e) hp hFit, ?_⟩
  intro arm
  have h := S.sturmEndpointSignInput_appended base hd he hDegree read rowStart hRead s query key arm
  have hTags : key.1.tags = tags := SymbolicSturmRow.TarskiTags.tags_bounded _ hFit
  rw [hTags] at h
  exact h

end PolynomialSystems
