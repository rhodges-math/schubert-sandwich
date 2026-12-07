import SchubertSandwich.AlgebraicAlgorithms.Algebra.Padded.TreeSchedule
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Carry.Packing

/-! # Correct stable wiring of the complete parallel split tree -/

namespace RelativizedClasses

open PolynomialSystems

private theorem pairedChildBits {A : Type*} {bits : ℕ} (encode : A → Fin bits → Bool)
    (children : A → A × A) (node : A) (side : Fin 2) (bit : Fin bits) :
    carryInputs (encode (children node).1) (encode (children node).2)
      ⟨side.val * bits + bit.val, by
        have hs := side.isLt
        have hb := bit.isLt
        rcases (show side.val = 0 ∨ side.val = 1 by omega) with h | h <;> rw [h] <;> omega⟩ =
      encode (pairedChild children node side) bit := by
  have hs := side.isLt
  have hb := bit.isLt
  rcases (show side.val = 0 ∨ side.val = 1 by omega) with h | h
  · simp only [carryInputs, pairedChild, h, zero_mul, zero_add, dite_eq_left hb, ite_true]
  · have hn : ¬ bits + bit.val < bits := by omega
    simp only [carryInputs, pairedChild, h, one_mul, dite_eq_right hn, Nat.add_sub_cancel_left,
      one_ne_zero, ite_false]

private theorem binaryTreeCore_bit {A : Type*} (child : LayerSchedule)
    (hresult : child.resultCount = 2 * child.literalCount)
    (encode : A → Fin child.literalCount → Bool) (children : A → A × A)
    (computes : ∀ a (i : Fin (2 * child.literalCount)),
      child.circuit.eval (encode a) (Fin.cast hresult.symm i) =
        carryInputs (encode (children a).1) (encode (children a).2) i)
    (root : A) (depth layer : ℕ) (hdepth : layer ≤ depth)
    (node : Fin (2 ^ layer)) (bit : Fin child.literalCount) :
    (binaryTreeCore child depth).contents (encode root)
      (repeatedScheduleBoundary (binaryTreeSeed child depth) (child.replicate (2 ^ depth)) layer)
      (binaryTreeNodeAddress child.width child.literalCount layer node.val bit.val) =
      encode (paddedBinaryNode children root layer node) bit := by
  let C := binaryTreeCore child depth
  let s := binaryTreeSeed child depth
  let B := child.replicate (2 ^ depth)
  induction layer generalizing bit with
  | zero =>
    simp only [binaryTreeNodeAddress, repeatedScheduleBoundary, Nat.zero_mul, Nat.add_zero,
      ite_true,
      paddedBinaryNode_zero]
    change C.contents (encode root) 0 bit.val = encode root bit
    change (if h : bit.val < child.literalCount then encode root ⟨bit.val, h⟩ else false) = _
    rw [dite_eq_left bit.isLt]
  | succ layer ih =>
    have hl : layer < depth := Nat.lt_of_succ_le hdepth
    let i : Fin (2 ^ layer) :=
      ⟨node.val / 2, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by
        simpa only [pow_succ] using node.isLt)⟩
    let side : Fin 2 := ⟨node.val % 2, Nat.mod_lt _ (by decide)⟩
    let block : Fin (2 ^ depth) := i.castLE (Nat.pow_le_pow_right (by decide) hl.le)
    let a := paddedBinaryNode children root layer i
    let cut := repeatedScheduleBoundary s B layer
    let args := fun (j : Fin (2 ^ depth)) (k : Fin child.literalCount) =>
      if layer = 0 ∧ j.val ≠ 0 then false
      else C.contents (encode root) cut
        (binaryTreeNodeAddress child.width child.literalCount layer j.val k.val)
    have load : args block = encode a := by
      funext k
      have active : ¬ (layer = 0 ∧ block.val ≠ 0) := by
        rintro ⟨hz, hn⟩
        have hi : node.val / 2 < 2 ^ layer := i.isLt
        have h0 : node.val / 2 < 1 := by simpa only [hz, pow_zero] using hi
        exact hn (show node.val / 2 = 0 by omega)
      simp only [args, active, ite_false]
      exact ih hl.le i k
    have hslot : side.val * child.literalCount + bit.val < 2 * child.literalCount := by
      have hs := side.isLt
      have hb := bit.isLt
      rcases (show side.val = 0 ∨ side.val = 1 by omega) with h | h <;> rw [h] <;> omega
    let k : Fin (2 * child.literalCount) := ⟨side.val * child.literalCount + bit.val, hslot⟩
    let j := Fin.cast hresult.symm k
    let wire : Fin child.width := Fin.castLE child.resultCount_le j
    rw [binaryTreeCore_next child depth layer hl, binaryTreeNodeAddress, ite_eq_right (by omega)]
    rw [Nat.add_assoc]
    change B.contents (child.packBlocks args) B.depth (block.val * child.width + wire.val) = _
    rw [child.replicate_contents args child.depth block wire, load]
    have h := (child.eval_eq_contents (encode a) j).symm.trans (computes a k)
    change child.contents (encode a) child.depth wire.val = _ at h
    rw [h]
    have e := pairedChildBits encode children a side bit
    change carryInputs (encode (children a).1) (encode (children a).2) k = _ at e
    rw [e, paddedBinaryNode_succ]

/-- The output is the contiguous in-order array of all final padded nodes. -/
theorem binaryTreeSchedule_eval {A : Type*} (child : LayerSchedule)
    (hresult : child.resultCount = 2 * child.literalCount)
    (encode : A → Fin child.literalCount → Bool) (children : A → A × A)
    (computes : ∀ a (i : Fin (2 * child.literalCount)),
      child.circuit.eval (encode a) (Fin.cast hresult.symm i) =
        carryInputs (encode (children a).1) (encode (children a).2) i)
    (root : A) (depth : ℕ) (node : Fin (2 ^ depth)) (bit : Fin child.literalCount) :
    (binaryTreeSchedule child depth).circuit.eval (encode root)
      ⟨node.val * child.literalCount + bit.val, block_address_lt node bit⟩ =
      encode (paddedBinaryNode children root depth node) bit := by
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents]
  change (AddressedGate.copy (binaryTreeNodeAddress child.width child.literalCount depth
    ((node.val * child.literalCount + bit.val) / child.literalCount)
    ((node.val * child.literalCount + bit.val) % child.literalCount))).eval _ = _
  rw [block_address_div node bit, block_address_mod node bit, AddressedGate.eval]
  exact binaryTreeCore_bit child hresult encode children computes root depth depth le_rfl node bit

end RelativizedClasses
