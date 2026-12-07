import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.SignVariationBank
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.PrimitiveDirs

/-! # Two ordered variations and their signed difference -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Run one sign-variation circuit for each of the two endpoints. -/
abbrev sturmVariationPair (q : ℕ) : LayerSchedule := (signVariationSchedule q).replicate 2

/-- Put the negative endpoint first, so it is the left operand of subtraction. -/
def sturmVariationArguments {q : ℕ} (negative positive : Fin (2 ^ q) → Option Bool) :
    Fin (sturmVariationPair q).literalCount → Bool :=
  (signVariationSchedule q).packBlocks fun b : Fin 2 =>
    signVariationInputs (if b.val = 0 then negative else positive)

/-- The two count words occupy the first registers of their separate blocks. -/
def sturmVariationDifferenceRoute (q wire : ℕ) : AddressedGate :=
  .copy (wire / 2 ^ q * (signVariationSchedule q).width + wire % 2 ^ q)

/-- Subtract the positive-endpoint variation from the negative-endpoint variation. -/
def sturmVariationDifference (q : ℕ) : LayerSchedule :=
  (sturmVariationPair q).routeInto (wordSubtractSchedule q) (sturmVariationDifferenceRoute q)

private theorem sturmVariationBlock_read {q : ℕ} (negative positive : Fin (2 ^ q) → Option Bool)
    (b : Fin 2) (bit : Fin (2 ^ q)) :
    let V := signVariationSchedule q
    (sturmVariationPair q).contents (sturmVariationArguments negative positive) V.depth
        (b.val * V.width + bit.val) =
      modularBit (signVariation (List.ofFn (if b.val = 0 then negative else positive)) :
        ZMod (2 ^ (2 ^ q))) bit := by
  intro V
  let i := bit.castLE (Nat.le_add_right _ 3)
  let j := i.castLE V.resultCount_le
  let args := fun k : Fin 2 => signVariationInputs (if k.val = 0 then negative else positive)
  change (V.replicate 2).contents (V.packBlocks args) V.depth (b.val * V.width + j.val) = _
  exact (V.replicate_contents args V.depth b j).trans
    ((V.eval_eq_contents (args b) i).symm.trans (signVariationSchedule_eval _ bit))

private theorem sturmVariationDifference_arguments {q : ℕ} (negative positive : Fin (2 ^ q)
    → Option Bool) :
    (fun i : Fin (2 * 2 ^ q) => (sturmVariationDifferenceRoute q i.val).eval
        ((sturmVariationPair q).contents (sturmVariationArguments negative positive)
          (sturmVariationPair q).depth)) =
      carryInputs
        (modularBit (signVariation (List.ofFn negative) : ZMod (2 ^ (2 ^ q))))
        (modularBit (signVariation (List.ofFn positive) : ZMod (2 ^ (2 ^ q)))) := by
  funext i
  obtain ⟨b, bit, he⟩ := exists_block_address i
  rw [sturmVariationDifferenceRoute, he, block_address_div b bit, block_address_mod b bit,
    AddressedGate.eval, sturmVariationBlock_read]
  by_cases hb : b.val = 0
  · have hi : i.val < 2 ^ q := by rw [he, hb, Nat.zero_mul, Nat.zero_add]; exact bit.isLt
    rw [ite_eq_left hb, carryInputs, dite_eq_left hi]
    congr 1
    exact Fin.ext (by rw [he, hb, Nat.zero_mul, Nat.zero_add])
  · have hb' : b.val = 1 := by have := b.isLt; omega
    have haddr : i.val = 2 ^ q + bit.val := by rw [he, hb', Nat.one_mul]
    have hi : ¬ i.val < 2 ^ q := by rw [haddr]; omega
    rw [ite_eq_right hb, carryInputs, dite_eq_right hi]
    congr 1
    exact Fin.ext (by change bit.val = i.val - 2 ^ q; omega)

/-- The output is the two variations' integer difference in a fixed-width word. -/
theorem sturmVariationDifference_eval {q : ℕ} (negative positive : Fin (2 ^ q) → Option Bool)
    (bit : Fin (2 ^ q)) :
    (sturmVariationDifference q).circuit.eval (sturmVariationArguments negative positive) bit =
      modularBit ((↑(signVariation (List.ofFn negative)) - ↑(signVariation (List.ofFn
        positive)) : ℤ) :
        ZMod (2 ^ (2 ^ q))) bit := by
  unfold sturmVariationDifference
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents,
    sturmVariationDifference_arguments,
    ← LayerSchedule.eval_eq_contents, wordSubtractSchedule_eval, Int.cast_sub, Int.cast_natCast,
      Int.cast_natCast]

/-- Both variations and the signed subtraction have compact connection descriptions. -/
theorem sturmVariationDifferenceDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => sturmVariationDifference (q x)) := by
  let V := signVariationDirectory hq
  apply (V.replicate (DirectoryNat.constant 2)).routeInto
    (PolynomialSystems.Berkowitz.wordSubtractDirectory hq)
  intro shape layer wire hs _ hw
  let n := (DirectoryNat.twoPow hq).comp hs
  exact .copy (((hw.div n).mul (V.width.comp hs)).add (hw.mod n))

end RelativizedClasses
