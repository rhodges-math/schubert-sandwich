import SchubertSandwich.Paper.DyadicCubeContraction
import SchubertSandwich.Paper.CertifiedMeshes
import SchubertSandwich.Paper.IntegerCubePredicates
import SchubertSandwich.Paper.RawPredicateFP

/-! # Affine image enclosure and deterministic rational membership -/

namespace Sandwich

open CompactIncidence CubeCovers Schubert.FinPermutation Complexity LinearProgramming Metric Set

/-- The approximate Jacobian bound and image enclosure at every admissible side length. -/
theorem dyadicOuterMembership_spec (n p : ℕ) (hn : 2 ≤ n) (hm : DyadicMeshAdmissible n p)
    (u v w : Equiv.Perm (Fin n)) (hb : length w = length u + length v)
    (q : Fin (coordinateDimension n) → ℝ) (data : RationalAffineData (coordinateDimension n))
    (hdata : data.Approximates (schubertCoords u v w hb) (schubertBranchMarker u v w hb)
      q (dyadicCubeEvalError p)) :
    ‖data.realLinear‖ ≤ (coverBound n : ℝ) + 1 ∧
    schubertCoords u v w hb ''
      closedBall q ((dyadicCubeSide p : ℝ) / 2) ⊆
        dyadicCubeOuter p data := by
  refine ⟨norm_dyadic_jacobian_le u v w hb q data hdata, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact schubert_image_mem_dyadicCubeOuter hn u v w hb p q hm data hdata hx

/-- Both shapes enclose the image. Membership at the evaluated rationals is the
exact integer comparison predicate, with deterministic polynomial running time. -/
theorem outerMembership_spec :
  (∀ (n s : ℕ), 2 ≤ n → ∀ (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v) (Q : SourceIndex n s)
    (data : RationalAffineData (coordinateDimension n)),
    let q : Fin (coordinateDimension n) → ℝ := fun i => sourceCenter n s Q i
    data.Approximates (schubertCoords u v w hb) (schubertBranchMarker u v w hb)
      q (targetMesh n s) →
    ∀ x ∈ closedBall q ((sourceMesh n s : ℝ) / 2),
      schubertCoords u v w hb x ∈ cubeOuter (s := s) data) ∧
  (∀ (n s : ℕ) (B : ℕ → ℕ → ℤ) (V T : ℕ → ℤ) (M : ℤ),
    let d := coordinateDimension n
    let D : ℤ := predicateDenominator n s
    let data := RationalAffineData.ofIntegerData D (Matrix.of fun i j : Fin d => B i j)
      (fun i : Fin d => V i) M
    (fun i : Fin d => (((T i : ℚ) / (D : ℚ) : ℚ) : ℝ)) ∈ cubeOuter (s := s) data ↔
      integerCubeOuter n s B (fun i => T i - V i)) ∧
  FPPred (fun z => integerCubeOuter (inputRank (verifierData z)) (inputAccuracy (verifierData z))
    (rawCoefficientMatrix z) (fun i => rawTargetNumerator z i - rawCoefficientValue z i)) := by
  refine ⟨?_, ?_, rawOuter_fpPred⟩
  · intro n s hn u v w hb Q data
    dsimp only
    intro hdata x hx
    exact schubert_image_mem_dyadicCubeOuter hn u v w hb (sourcePrecision n s)
      (fun i => (sourceCenter n s Q i : ℝ))
      (meshMargins (by omega : 0 < n) s).1 data hdata hx
  · intro n s B V T M
    exact mem_cubeOuter_iff_integer n s B V M T

end Sandwich
