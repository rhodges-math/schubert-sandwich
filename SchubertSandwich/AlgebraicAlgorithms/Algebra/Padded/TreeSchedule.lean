import SchubertSandwich.AlgebraicAlgorithms.Algebra.Padded.TreeAddress
import SchubertSandwich.AlgebraicAlgorithms.Algebra.RepeatedSchedule
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ScheduleRouting

/-! # A complete padded split tree as a repeated schedule -/

namespace RelativizedClasses

open PolynomialSystems

/-- A node is read in the root prefix at layer zero and in its parent's
two-child output prefix at each subsequent layer. -/
def binaryTreeNodeAddress (width bits layer index bit : ℕ) : ℕ :=
  if layer = 0 then bit else (index / 2) * width + (index % 2) * bits + bit

/-- Each new block receives its own node from the parent block and side bit.
Round zero loads the one root slot. -/
def binaryTreeRoundRoute (width bits round wire : ℕ) : AddressedGate :=
  let block := wire / width
  let bit := wire % width
  if bit < bits then
    if round = 0 ∧ block ≠ 0 then .constant false
    else .copy (binaryTreeNodeAddress width bits round block bit)
  else .constant false

/-- The initial register array contains only the encoded root. -/
abbrev binaryTreeSeed (child : LayerSchedule) (depth : ℕ) : LayerSchedule where
  literalCount := child.literalCount
  resultCount := child.literalCount
  width := 2 ^ depth * child.width
  literalCount_le := child.literalCount_le.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos depth))
  resultCount_le := child.literalCount_le.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos depth))
  depth := 0
  gate _ _ := .constant false

/-- Every parallel split reaches the next boundary in the same allocated width. -/
abbrev binaryTreeCore (child : LayerSchedule) (depth : ℕ) : LayerSchedule :=
  repeatedSchedule (binaryTreeSeed child depth) (child.replicate (2 ^ depth)) depth rfl
    (binaryTreeRoundRoute child.width child.literalCount)

/-- Copy the final active nodes in order to a contiguous output. -/
abbrev binaryTreeSchedule (child : LayerSchedule) (depth : ℕ) : LayerSchedule :=
  (binaryTreeCore child depth).routeInto (bitSource (2 ^ depth * child.literalCount))
    (fun wire => .copy (binaryTreeNodeAddress child.width child.literalCount depth
      (wire / child.literalCount) (wire % child.literalCount)))

private theorem binaryTreeRoundInputs {child : LayerSchedule} {depth round : ℕ}
    (prior : ℕ → Bool) :
    (fun wire : Fin (child.replicate (2 ^ depth)).literalCount =>
      (binaryTreeRoundRoute child.width child.literalCount round wire.val).eval prior) =
    child.packBlocks (fun (block : Fin (2 ^ depth)) (bit : Fin child.literalCount) =>
      if round = 0 ∧ block.val ≠ 0 then false
      else prior (binaryTreeNodeAddress child.width child.literalCount round block.val
        bit.val)) := by
  funext wire
  unfold binaryTreeRoundRoute LayerSchedule.packBlocks
  by_cases h : wire.val % child.width < child.literalCount
  · rw [ite_eq_left h, dite_eq_left h]
    dsimp only
    by_cases hz : round = 0 ∧ wire.val / child.width ≠ 0
    · rw [ite_eq_left hz, ite_eq_left hz, AddressedGate.eval]
    · rw [ite_eq_right hz, ite_eq_right hz, AddressedGate.eval]
  · rw [ite_eq_right h, dite_eq_right h, AddressedGate.eval]

/-- A node in round r gets exactly the previous boundary value at its
child-selected address. -/
theorem binaryTreeCore_next (child : LayerSchedule) (depth round : ℕ) (hr : round < depth)
    (input : Fin child.literalCount → Bool) :
    let core := binaryTreeCore child depth
    let bank := child.replicate (2 ^ depth)
    let cut := repeatedScheduleBoundary (binaryTreeSeed child depth) bank round
    let next := repeatedScheduleBoundary (binaryTreeSeed child depth) bank (round + 1)
    let args := fun (block : Fin (2 ^ depth)) (bit : Fin child.literalCount) =>
      if round = 0 ∧ block.val ≠ 0 then false
      else core.contents input cut
        (binaryTreeNodeAddress child.width child.literalCount round block.val bit.val)
    core.contents input next = bank.contents (child.packBlocks args) bank.depth := by
  dsimp only
  have h := repeatedSchedule_next
    (seed := binaryTreeSeed child depth) (s := child.replicate (2 ^ depth))
    hr rfl (binaryTreeRoundRoute child.width child.literalCount) input
  dsimp only at h
  rw [h, binaryTreeRoundInputs]

end RelativizedClasses
