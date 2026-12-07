import SchubertSandwich.Paper.CompressionCoverageCases

/-! # Raw upper witnesses select rational discrepancy slabs

The Boolean semantics supplies outer membership and core exclusion. Certified
source-center evaluation bounds the affine matrix, so the selected rational descriptor
has the ambient and pivot widths required by the compressed grid decoder.
-/

namespace Sandwich

open CubeCovers CubeCovers.DiscrepancySlab Matrix Encodings
open scoped BigOperators

/-- The rational matrix extracted from a valid nontrivial verifier input is bounded. -/
theorem rawCoefficientData_rowSumMax_le (z : List Bool)
    (hy : NontrivialCode (verifierData z)) :
    rationalRowSumMax (rawCoefficientData z).linear ≤
      (coverBound (inputRank (verifierData z)) : ℚ) + 1 := by
  let code := inputTriple (verifierData z)
  have hvalid : ValidPermutationTriple code := hy.1.1.2.1
  have hbalanced : inputIsBalanced code := hy.1.2
  have haccurate := sourceCenterCoefficientData_accurate code hvalid hbalanced
    (inputAccuracy (verifierData z))
    (sourceIndexOfBits (inputRank (verifierData z)) (inputAccuracy (verifierData z))
      (verifierWitness z))
  have hnorm := norm_rational_jacobian_le hy.2
    (inputPermutation 0 code hvalid) (inputPermutation 1 code hvalid)
    (inputPermutation 2 code hvalid) ((inputIsBalanced_iff code hvalid).mp hbalanced)
    _ _ haccurate
  rw [← rawCoefficientData_eq_sourceCenter z] at hnorm
  apply (Rat.cast_le (K := ℝ)).mp
  rw [Rat.cast_add, Rat.cast_natCast, Rat.cast_one, cast_rationalRowSumMax]
  exact hnorm

private theorem event_discrepancy_geometry {n s : ℕ}
    (coeffs : SourceIndex n s → RationalAffineData (coordinateDimension n))
    (witness : CoverWitness n s) (point : Fin (coordinateDimension n) → ℚ)
    (hu : (fun i => (point i : ℝ)) ∈ upperEvent coeffs witness)
    (hl : (fun i => (point i : ℝ)) ∉ lowerEvent coeffs witness) :
    (fun i => (point i : ℝ)) ∈ cubeOuter (s := s) (coeffs witness.1) ∧
      (cubeGood (s := s) (coeffs witness.1) →
        (fun i => (point i : ℝ)) ∉ cubeInner (s := s) (coeffs witness.1)) := by
  exact ⟨hu.2.1, fun hg hi => hl ⟨hu, hg, hi⟩⟩

/-- An upper-accepted, lower-rejected raw witness lies in the outer set and misses the
inner set whenever the source cube passes the good-cube test. -/
theorem raw_discrepancy_geometry (z : List Bool) (hz : ValidVerifier z)
    (hy : NontrivialCode (verifierData z))
    (hupper : rawUpper z = true) (hlower : rawLower z = false) :
    let n := inputRank (verifierData z)
    let s := inputAccuracy (verifierData z)
    let point := targetCenter n s (targetIndexOfBits n s (verifierSeed z))
    (fun i => (point i : ℝ)) ∈ cubeOuter (s := s) (rawCoefficientData z) ∧
      (cubeGood (s := s) (rawCoefficientData z) →
        (fun i => (point i : ℝ)) ∉ cubeInner (s := s) (rawCoefficientData z)) := by
  let n := inputRank (verifierData z)
  let s := inputAccuracy (verifierData z)
  let coeffs : SourceIndex n s → RationalAffineData (coordinateDimension n) :=
    sourceCenterCoefficientData (inputTriple (verifierData z)) s
  let index : SourceIndex n s := sourceIndexOfBits n s (verifierWitness z)
  let point : Fin (coordinateDimension n) → ℚ :=
    targetCenter n s (targetIndexOfBits n s (verifierSeed z))
  obtain ⟨hslot, hevent⟩ := (rawUpper_event_iff z hz hy).mp hupper
  let witness : CoverWitness n s :=
    (index, ⟨slotOfWitnessBits n s (verifierWitness z), hslot⟩)
  have hu : (fun i => (point i : ℝ)) ∈ upperEvent coeffs witness := hevent
  have hnot : (fun i => (point i : ℝ)) ∉ lowerEvent coeffs witness := by
    intro hmem
    have haccept : rawLower z = true :=
      (rawLower_event_iff z hz hy).mpr ⟨hslot, hmem⟩
    exact Bool.false_ne_true (hlower.symm.trans haccept)
  have hsource := event_discrepancy_geometry coeffs witness point hu hnot
  have heq : rawCoefficientData z = coeffs index := rawCoefficientData_eq_sourceCenter z
  have hgeometry :
      (fun i => (point i : ℝ)) ∈ cubeOuter (s := s) (rawCoefficientData z) ∧
      (cubeGood (s := s) (rawCoefficientData z) →
        (fun i => (point i : ℝ)) ∉ cubeInner (s := s) (rawCoefficientData z)) := by
    rw [heq]
    exact hsource
  exact hgeometry

/-- Every upper-accepted, lower-rejected witness has a certified rational slab.
In the small case its returned signed row passes the exact cutoff test; the large case
uses the first maximal inverse row, and the bad case has row zero and sign false. -/
theorem exists_raw_discrepancy_coverage (z : List Bool) (hz : ValidVerifier z)
    (hy : NontrivialCode (verifierData z))
    (hupper : rawUpper z = true) (hlower : rawLower z = false) :
    let n := inputRank (verifierData z)
    let s := inputAccuracy (verifierData z)
    let data := rawCoefficientData z
    let t := targetCenter n s (targetIndexOfBits n s (verifierSeed z))
    ∃ (row : Fin (coordinateDimension n)) (negative : Bool) (pivot : Fin (coordinateDimension n)),
      CompressionCoverageCertificate n s data t row negative pivot ∧
      (data.RationalGood (targetMesh n s) (coverBound n) (sourceMesh n s) →
        data.inverseNorm ^ 2 * sourceMesh n s ≤ 1 →
        goodCutoff data (sourceMesh n s) ((coverBound n : ℚ) * sourceMesh n s ^ 2 / 4) ≤
          signedInverseRow data row negative ⬝ᵥ (t - data.value)) ∧
      (data.RationalGood (targetMesh n s) (coverBound n) (sourceMesh n s) →
        ¬data.inverseNorm ^ 2 * sourceMesh n s ≤ 1 →
        IsFirstAbsMax (fun j => ∑ k, |rationalMatrixInverse data.linear j k|) row) ∧
      (¬data.RationalGood (targetMesh n s) (coverBound n) (sourceMesh n s) →
        row = ⟨0, coordinateDimension_pos (by have := hy.2; omega : 0 < n)⟩ ∧
          negative = false) := by
  have hgeometry := raw_discrepancy_geometry z hz hy hupper hlower
  exact exists_compressionCoverage (by have := hy.2; omega) (rawCoefficientData z) _
    (rawCoefficientData_rowSumMax_le z hy) hgeometry.1 hgeometry.2

end Sandwich
