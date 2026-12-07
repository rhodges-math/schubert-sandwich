import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.AugmentedShapeCaps

/-! # The descriptors of the projected Boolean formula prefix -/

namespace PolynomialSystems

open WithinExponent

/-- At an active stage the next shape descriptor bounds the augmented projection of the current
state. -/
theorem renegarProject_describes_augmented (limit stage : ℕ) (shape : RealQEShape)
    (active : stage < shape.blocks.length) (within : stage ≤ limit)
    (S : BlockState (renegarRemainingBlocks shape (stage + 1) ++
      [renegarBlockFromRight shape stage active]))
    (description : (renegarAugmentedParameters limit shape stage).Describes S) :
    (renegarAugmentedParameters limit shape (stage + 1)).Describes
      ((renegarAugmentedParameters limit shape stage).projectAugmented S description) := by
  let s := renegarBlockScale shape
  let L := s ^ renegarAugmentedPower stage
  let p := renegarAugmentedParameters limit shape stage
  have caps : WithinExponent L p.tests ∧ WithinExponent L p.degree :=
    renegarAugmentedParameters_shapeCaps limit stage shape
  have dimension : (renegarBlockFromRight shape stage active).2 + 2 ≤ s := by
    rw [← renegarBlockWidthFromRight_eq shape active]
    have d := renegarBlockWidthFromRight_le shape stage
    unfold s renegarBlockScale RealQEShape.geometrySize
    omega
  have evenDegree : WithinExponent (L + 2) p.evenDegree :=
    ((show WithinExponent 1 2 by decide).mul caps.2.succ).mono (by omega)
  have growth := renegarAugmentedProjectionExponent_stage limit stage shape within
  have after := p.advanceAugmented_describes S description dimension
    (caps.1.mono (Nat.le_add_right L 2)) evenDegree growth
  rw [renegarAugmentedParameters, ite_eq_left active, renegarBlockWidthFromRight_eq shape active]
  exact after

private theorem description_cast {p : RenegarBlockParameters} {a b : List RealBlock}
    (e : a = b) (S : BlockState a) :
    p.Describes (e ▸ S : BlockState b) ↔ p.Describes S := by
  cases e
  rfl

private theorem meaning_cast {a b : List RealBlock} (e : a = b) (S : BlockState a) (x : ℝ) :
    quantifyRealBlocks b (e ▸ S : BlockState b).truth x = quantifyRealBlocks a S.truth x := by
  cases e
  rfl

end PolynomialSystems
