import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Capacity.Renegar

/-! # The common radix fits the original unprojected coefficient bank -/

namespace RelativizedClasses

open PolynomialSystems

/-- The radix used by the Sturm circuit exceeds one and the initial degree bound. -/
theorem renegarSturmRadix_initialBounds (limit : ℕ) (shape : RealQEShape) :
    1 < renegarSturmRadix limit shape ∧ shape.degreeBound < renegarSturmRadix limit shape := by
  let t := renegarBlockScale shape
  let p := renegarAugmentedPower (limit + 1)
  have hp : 1 ≤ p := by
    have h := Nat.two_pow_pos (limit + 1)
    unfold p renegarAugmentedPower
    omega
  have ht : 0 < t := (by decide : 0 < 3).trans_le (renegarBlockScale_three_le shape)
  have hE : t ≤ renegarAugmentedProjectionExponent limit shape := by
    change t ≤ t ^ p
    simpa only [pow_one] using Nat.pow_le_pow_right ht hp
  have hRadix : t < renegarSturmRadix limit shape :=
    hE.trans_lt Nat.lt_two_pow_self
  have hDegree : shape.degreeBound ≤ t := by
    unfold t renegarBlockScale RealQEShape.geometrySize; omega
  exact ⟨(show 1 ≤ t from ht).trans_lt hRadix, hDegree.trans_lt hRadix⟩

end RelativizedClasses
