import SchubertSandwich.Paper.SourceCenterAccuracy
import SchubertSandwich.Paper.CubeCenterTable
import SchubertSandwich.Paper.CompressionDecoder
import SchubertSandwich.Paper.CubePredicates

/-! # One center evaluator for retention, verification and decoding -/

namespace Sandwich

open CubeCovers CompactIncidence Encodings Complexity LinearProgramming

/-- The retention estimate and the exact rational data shared by both programs. -/
theorem retainedCubes_spec :
  (∀ (z : List Bool) (hz : ValidPermutationTriple z) (hb : inputIsBalanced z)
    (p : ℕ) (Q : CubeIndex (inputDimension z) p),
    let data := cubeCenterCoefficientData z p Q
    let q := fun i => (dyadicCubeCenter (inputDimension z) p Q i : ℝ)
    let g := schubertBranchMarker (inputPermutation 0 z hz) (inputPermutation 1 z hz)
      (inputPermutation 2 z hz) ((inputIsBalanced_iff z hz).mp hb)
    |g q - (data.marker : ℝ)| ≤ ((2 : ℝ) ^ (3 * p))⁻¹ ∧
      (cubeRetained data ↔ (data.marker : ℝ) ≤ 1)) ∧
  (∀ (Z X : List Bool → List Bool) (P : List Bool → ℕ), Z ∈ FP → X ∈ FP → UnaryFn P →
    (fun y => cubeCenterTable (Z y) (P y)
      (fixedFields (P y) (coordinateDimension (inputDimension (Z y))) (X y))) ∈ FP) ∧
  ∀ code : List Bool,
    let z := compressionWire code
    let input := verifierData z
    let n := inputRank input
    let s := inputAccuracy input
    rawCoefficientData z = cubeCenterCoefficientData (inputTriple input) (sourcePrecision n s)
      (sourceIndexOfBits n s (verifierWitness z)) := by
  refine ⟨?_, fun _ _ _ => cubeCenterTable_mem_FP, fun code => rawCoefficientData_eq_sourceCenter _⟩
  intro z hz hb p Q
  exact ⟨(cubeCenterCoefficientData_accurate z hz hb p Q).2.2, cubeRetained_iff_real _⟩

end Sandwich
