import SchubertSandwich.CompactIncidence.DiskImage
import SchubertSandwich.RationalRotations.Projective

/-! # Bott–Samelson images in disk coordinates

Every reduced replacement construction gives its Schubert variety. The rotation block
realizes every replacement, with the finite line chart on the open disk and the remaining
line on its unit circle.
-/

namespace CompactIncidence

open FlagVarieties SchubertIntersections Schubert.FinPermutation RationalRotations

/-- The full image and each one-step line chart in the Bott–Samelson construction. -/
theorem bottSamelsonImages_spec :
  ∀ (n : ℕ), 2 ≤ n →
    (∀ (A : List (Fin (n - 1)))
      (_hred : (applyRightAdjacentWord (A.map adjacentPositionOfIndex)
        (Equiv.refl (Fin n))).length = A.length),
      bottSamelsonImage A = schubertSet (applyRightAdjacentWord
        (A.map adjacentPositionOfIndex) (Equiv.refl (Fin n))) ∧
      diskWordFlag A.get '' {z : Fin A.length → ℂ | ∀ i, ‖z i‖ ≤ 1} =
        bottSamelsonImage A) ∧
    (∀ (V : Matrix.unitaryGroup (Fin n) ℂ) (a : Fin (n - 1)) (G : CoordinateFlag ℂ n),
      let g := Unitary.toUnits V
      FlagStepRelated a (matrixFlag g.val
        ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)) G →
      ∃ z : ℂ, ‖z‖ ≤ 1 ∧ matrixFlag (g * diskRotationUnit a z).val
        ((Matrix.isUnit_iff_isUnit_det _).mp (g * diskRotationUnit a z).isUnit) = G) ∧
    Set.BijOn projectiveParameter {z : ℂ | ‖z‖ < 1} Set.univ ∧
    ∀ z : ℂ, ‖z‖ = 1 → rotationBlock z 0 0 = 0 ∧ rotationBlock z 1 0 ≠ 0 := by
  intro n _
  refine ⟨?_, ?_, projectiveParameter_bijective, ?_⟩
  · intro A hred
    exact ⟨bottSamelsonImage_eq_schubertSet A hred, diskWordFlag_closedImage_bott A⟩
  · intro V a G
    exact exists_diskRotation_step (Unitary.toUnits V) a G
  · intro z hz
    exact rotationBlock_unit_circle_first_column hz

end CompactIncidence
