import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.WidthPadding

/-! # Resource bounds after reserving unused directory wires -/

namespace RelativizedClasses

/-- The compact base is polynomial in a resource that bounds the original circuit and shape. -/
theorem directoryPaddingBase_resource {family : List Bool → LayerSchedule} {shape : List Bool}
    {resource power shapeFactor : ℕ} (enough : 2 ≤ resource)
    (shapeBound : shape.length ≤ shapeFactor * resource)
    (depthBound : (family shape).depth ≤ resource ^ power)
    (widthBound : (family shape).width ≤ 2 ^ resource ^ power) :
    directoryPaddingBase family shape ≤ resource ^ (max power 1 + (shapeFactor + 5)) := by
  let s := family shape
  let t := max power 1
  let z := resource ^ t
  have resourcePos : 0 < resource := by omega
  have tPositive : 1 ≤ t := le_max_right _ _
  have degree : power ≤ t := le_max_left _ _
  have resourceToZ : resource ≤ z := by
    simpa only [pow_one, z] using Nat.pow_le_pow_right resourcePos tPositive
  have dimToZ : resource ^ power ≤ z := Nat.pow_le_pow_right resourcePos degree
  have shapeToZ := shapeBound.trans (Nat.mul_le_mul_left _ resourceToZ)
  have depthSize : s.depth.size ≤ z :=
    ((Nat.size_le.mpr Nat.lt_two_pow_self : s.depth.size ≤ s.depth).trans depthBound).trans dimToZ
  have widthSize : s.width.size ≤ z + 1 := by
    apply Nat.size_le.mpr
    have old : s.width ≤ 2 ^ z :=
      widthBound.trans (Nat.pow_le_pow_right (by decide : 0 < 2) dimToZ)
    rw [pow_succ']
    have h : 0 < (2 : ℕ) ^ z := Nat.two_pow_pos z
    omega
  have bound : directoryPaddingBase family shape ≤ (shapeFactor + 5) * z := by
    unfold directoryPaddingBase ParallelBitCircuit.addressSpace
    change 1 + shape.length + s.depth.size + s.width.size + 1 ≤ _
    rw [Nat.add_mul]
    omega
  have constant : shapeFactor + 5 ≤ resource ^ (shapeFactor + 5) :=
    (Nat.lt_two_pow_self.le : shapeFactor + 5 ≤ 2 ^ (shapeFactor + 5)).trans
      (Nat.pow_le_pow_left enough _)
  refine bound.trans ?_
  rw [show max power 1 = t from rfl, pow_add, Nat.mul_comm (resource ^ t)]
  exact Nat.mul_le_mul_right z constant

/-- Padding adds a fixed resource exponent and preserves the depth bound from the original
family. -/
theorem directoryPaddedWidth_resource {family : List Bool → LayerSchedule} {shape : List Bool}
    {resource power shapeFactor : ℕ} (padding : ℕ) (enough : 2 ≤ resource)
    (shapeBound : shape.length ≤ shapeFactor * resource)
    (depthBound : (family shape).depth ≤ resource ^ power)
    (widthBound : (family shape).width ≤ 2 ^ resource ^ power) :
    (directoryPaddedSchedule family padding shape).width ≤
      2 ^ resource ^ ((max power 1 + (shapeFactor + 5)) * (padding + 1)) :=
  directoryPaddedWidth_le (directoryPaddingBase_resource enough shapeBound depthBound widthBound)

end RelativizedClasses
