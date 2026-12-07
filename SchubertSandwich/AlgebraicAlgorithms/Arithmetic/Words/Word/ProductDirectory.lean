import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.AdderDirectory
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Balanced.BankDirectory
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.ProductBank

/-! # Compact arithmetic directories for multiplication and sum banks -/

namespace RelativizedClasses

open Complexity

private theorem productSeedDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => productSeedSchedule (q x)) := by
  let n := DirectoryNat.twoPow hq
  let hA := carryAdderDirectory hq
  let W := n.mul hA.width
  refine ⟨(DirectoryNat.constant 2).mul n, W, DirectoryNat.constant 1, W, ?_⟩
  intro shape layer wire hshape _ hw
  let room := hA.width.comp hshape
  let width := n.comp hshape
  let block := hw.div room
  let bit := hw.mod room
  exact .branch ((bit.lt width).and (block.le bit)) (.conj (bit.sub block) (width.add block))
    (DirectoryGate.constant false)

/-- The partial product layer and carry tree are uniformly described on short words. -/
theorem productDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => productSchedule (q x)) := by
  let hA := carryAdderDirectory hq
  let w := DirectoryNat.twoPow hq
  exact (productSeedDirectory hq).append ((DirectoryNat.ofUnary hq).mul
    (hA.depth.add (DirectoryNat.constant 1))) w
    (fun x => (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans (productSeedSchedule
      _).literalCount_le)
    (hA.balancedRouter w w)

/-- The modular sum bank uses the same compact carry recipe. -/
theorem wordSumDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => wordSumSchedule (q x)) := by
  let hA := carryAdderDirectory hq
  let w := DirectoryNat.twoPow hq
  let W := w.mul hA.width
  exact (LayerDirectory.source W).append ((DirectoryNat.ofUnary hq).mul
    (hA.depth.add (DirectoryNat.constant 1))) w (fun x =>
      (carryAdderSchedule (q x)).resultCount_le.trans
        (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))) (hA.balancedRouter w w)

/-- An arbitrarily padded product bank repeats the checked word product. -/
theorem wordProductBankDirectory {q t : List Bool → ℕ} (hq : UnaryFn q) (ht : UnaryFn t) :
    LayerDirectory (fun x => wordProductBank (q x) (t x)) :=
  (productDirectory hq).encodedProductBank (DirectoryNat.twoPow hq) ht (fun _ => rfl)

end RelativizedClasses
