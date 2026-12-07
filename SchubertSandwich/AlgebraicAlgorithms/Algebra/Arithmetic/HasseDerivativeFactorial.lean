import SchubertSandwich.AlgebraicAlgorithms.Algebra.Routing.FactorBankRouting
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Geometric.NumeratorFrames
import Mathlib.Data.Nat.Factorial.BigOperators

/-! # A balanced product computes the factorial of the requested derivative order -/

namespace RelativizedClasses

open Complexity Finset
open scoped BigOperators

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private def factorialFactor (order slot : ℕ) : ℕ :=
  if slot < order then slot + 1 else 1

/-- Put one factorial factor in each low word of the balanced multiplier bank. -/
def factorialWordOperand (q order wire : ℕ) : AddressedGate :=
  let width := (productSchedule q).width
  let bit := wire % width
  if bit < 2 ^ q then .constant ((factorialFactor order (wire / width)).testBit bit)
  else .constant false

/-- The positive factorial is produced without coefficient inputs. -/
abbrev factorialWordSchedule (q order : ℕ) : LayerSchedule :=
  (bitSource 0).routeInto (wordProductBank q q) (factorialWordOperand q order)

private theorem factorialWordOperand_pack (q order : ℕ) (read : ℕ → Bool) :
    (fun i : Fin (wordProductBank q q).literalCount =>
      (factorialWordOperand q order i.val).eval read) =
      wordProductBankInputs (q := q) (t := q) (fun j => (factorialFactor order j : Word q)) := by
  let P := productSchedule q
  let values := fun j => (factorialFactor order j : Word q)
  funext i
  obtain ⟨slot, bit, hi⟩ := exists_block_address i
  have h : i = ⟨slot.val * P.width + bit.val, block_address_lt slot bit⟩ := Fin.ext hi
  rw [h, wordProductBankInputs_bit values]
  let address := slot.val * P.width + bit.val
  have hDiv : address / P.width = slot.val := block_address_div slot bit
  have hMod : address % P.width = bit.val := block_address_mod slot bit
  change (if address % P.width < 2 ^ q then AddressedGate.constant
    ((factorialFactor order (address / P.width)).testBit (address % P.width))
    else .constant false).eval read = _
  rw [hDiv, hMod]
  by_cases hb : bit.val < 2 ^ q
  · rw [ite_eq_left hb, AddressedGate.eval, dite_eq_left hb]
    exact (modularBit_natCast (factorialFactor order slot.val) ⟨bit.val, hb⟩).symm
  · rw [ite_eq_right hb, AddressedGate.eval, dite_eq_right hb]

private theorem factorialPaddedProduct (q order : ℕ) (hOrder : order ≤ 2 ^ q) :
    (∏ j ∈ range (2 ^ q), (factorialFactor order j : Word q)) = (order.factorial : Word q) := by
  have hTail : (∏ j ∈ range order, (factorialFactor order j : Word q)) =
      ∏ j ∈ range (2 ^ q), (factorialFactor order j : Word q) := by
    apply prod_subset (range_subset_range.mpr hOrder)
    intro j _ hj
    rw [factorialFactor, ite_eq_right (fun h => hj (mem_range.mpr h)), Nat.cast_one]
  rw [← hTail, ← Nat.cast_prod]
  congr 1
  rw [Nat.factorial_eq_prod_range_add_one]
  exact prod_congr rfl (fun j hj => ite_eq_left (mem_range.mp hj))

/-- At every bit the output is the exact modular word of the factorial. -/
theorem factorialWordSchedule_eval {q order : ℕ} (hOrder : order ≤ 2 ^ q)
    (input : Fin (factorialWordSchedule q order).literalCount → Bool) (i : Fin (2 ^ q)) :
    (factorialWordSchedule q order).circuit.eval input i =
      modularBit (order.factorial : Word q) i := by
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, factorialWordOperand_pack,
    ← LayerSchedule.eval_eq_contents, wordProductBank_eval, factorialPaddedProduct q order hOrder]

/-- Each operand depends only on the compact factorial order and the factor's address. -/
theorem factorialWordSchedule_directory {q order : List Bool → ℕ} (hq : UnaryFn q)
    (ho : DirectoryNat order) :
    LayerDirectory (fun x => factorialWordSchedule (q x) (order x)) := by
  let n := DirectoryNat.twoPow hq
  let w := (productDirectory hq).width
  apply (LayerDirectory.source (DirectoryNat.constant 0)).routeInto (wordProductBankDirectory hq hq)
  intro packet _ wire hp _ hw
  let slot := hw.div (w.comp hp)
  let bit := hw.mod (w.comp hp)
  let one := DirectoryNat.constant 1
  let factor := DirectoryNat.branch (slot.lt (ho.comp hp)) (slot.add one) one
  exact .branch (bit.lt (n.comp hp)) (.literal (factor.testBit bit)) (DirectoryGate.constant false)

end RelativizedClasses
