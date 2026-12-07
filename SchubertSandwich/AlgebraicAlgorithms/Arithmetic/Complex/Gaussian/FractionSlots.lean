import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionMulRecord
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.FractionDirectory
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelPairReadout

/-! # Gaussian fraction operations on two packed record slots -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev F (q : ℕ) := 3 * 2 ^ q

/-- A contiguous bit of any complete fraction record reads its ordinary encoding. -/
theorem gaussianFractionRecordsBits_block_read {q count : ℕ} (args : Fin count → GaussianFraction)
    (slot : Fin count) (bit : Fin (F q)) :
    (bitSource (count * F q)).contents (gaussianFractionRecordsBits args) 0
      (slot.val * F q + bit.val) = gaussianFractionRecordBits (args slot) bit := by
  let j : Fin (count * F q) := ⟨slot.val * F q + bit.val, block_address_lt slot bit⟩
  change (bitSource (count * F q)).contents _ 0 j.val = _
  rw [bitSource_contents]
  simp only [gaussianFractionRecordsBits, LayerSchedule.packBlocks, j, block_address_div slot bit,
    block_address_mod slot bit, dite_eq_left bit.isLt]


/-- Select one whole fraction record from the input prefix. -/
abbrev fractionSlotSchedule (q count slot : ℕ) : LayerSchedule :=
  (bitSource (count * F q)).routeInto (bitSource (F q)) (fun i => .copy (slot * F q + i))

/-- Selection does not alter either signed numerator or the shared denominator. -/
theorem fractionSlotSchedule_eval {q count : ℕ} (f : Fin count → GaussianFraction)
    (slot : Fin count) (i : Fin (F q)) :
    (fractionSlotSchedule q count slot.val).circuit.eval (gaussianFractionRecordsBits f) i =
      gaussianFractionRecordBits (f slot) i := by
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents,
    AddressedGate.eval]
  exact gaussianFractionRecordsBits_block_read f slot i

/-- A selected slot follows one address multiplication and one addition. -/
theorem fractionSlotDirectory {q count slot : List Bool → ℕ} (hq : UnaryFn q)
    (hc : DirectoryNat count) (hs : DirectoryNat slot) :
    LayerDirectory (fun x => fractionSlotSchedule (q x) (count x) (slot x)) := by
  let f := (DirectoryNat.constant 3).mul (DirectoryNat.twoPow hq)
  apply (LayerDirectory.source (hc.mul f)).routeInto (LayerDirectory.source f)
  intro shape layer wire hf _ hw
  exact .copy (((hs.comp hf).mul (f.comp hf)).add hw)

/-- Select the two fraction slots in the order required by an operation. -/
def fractionBinaryRoute (q left right wire : ℕ) : AddressedGate :=
  if wire < F q then .copy (left * F q + wire) else .copy (right * F q + (wire - F q))

/-- Read two addressed fractions and perform the selected arithmetic operation. -/
abbrev fractionBinarySchedule (q count left right : ℕ) (op : GaussianFractionOperation)
    : LayerSchedule :=
  (bitSource (count * F q)).routeInto (gaussianFractionSchedule q op) (fractionBinaryRoute
    q left right)

/-- The operation on the selected source records is exact modulo the common arithmetic word. -/
theorem fractionBinarySchedule_eval {q count : ℕ} (hq : 3 ≤ 2 ^ q)
    (f : Fin count → GaussianFraction) (left right : Fin count) (op : GaussianFractionOperation)
    (hn : op = .reciprocal → 0 < (f left).squaredNumeratorNorm) (i : Fin (F q)) :
    let x := f left
    let y := f right
    let u := match op with | .add => x.add y | .mul => x.mul y | .reciprocal => x.inv
    (fractionBinarySchedule q count left.val right.val op).circuit.eval (gaussianFractionRecordsBits
      f) i =
      gaussianFractionRecordBits u i := by
  intro x y u
  let A := bitSource (count * F q)
  let G := gaussianFractionSchedule q op
  let X := gaussianFractionRecordBits (q := q) x
  let Y := gaussianFractionRecordBits (q := q) y
  let src := gaussianFractionRecordsBits (q := q) f
  have loaded : (fun j : Fin G.literalCount => (fractionBinaryRoute q left.val right.val j.val).eval
      (A.contents src 0)) = binaryBitInputs (gaussianFractionLiteralCount q op) X Y := by
    funext j
    simp only [fractionBinaryRoute, binaryBitInputs, carryInputs, Fin.val_cast]
    by_cases h : j.val < F q
    · rw [ite_eq_left h, dite_eq_left h, AddressedGate.eval]
      exact gaussianFractionRecordsBits_block_read f left ⟨j.val,h⟩
    · rw [ite_eq_right h, dite_eq_right h, AddressedGate.eval]
      let k : Fin (F q) := ⟨j.val - F q, by
        have hL : G.literalCount = 2 * F q := gaussianFractionLiteralCount q op
        have hJ := (j.cast hL).isLt
        rw [Fin.val_cast] at hJ
        omega⟩
      exact gaussianFractionRecordsBits_block_read f right k
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents]
  change G.contents _ G.depth i.val = _
  rw [loaded, ← G.eval_eq_contents]
  cases op <;> exact gaussianFractionRecord_eval hq _ (f left) (f right) hn i

/-- The selected slots only affect the compact input addresses. -/
theorem fractionBinaryDirectory {q count left right : List Bool → ℕ} (hq : UnaryFn q)
    (hc : DirectoryNat count) (hl : DirectoryNat left) (hr : DirectoryNat right)
      (op : GaussianFractionOperation) :
    LayerDirectory (fun x => fractionBinarySchedule (q x) (count x) (left x) (right x) op) := by
  let f := (DirectoryNat.constant 3).mul (DirectoryNat.twoPow hq)
  apply (LayerDirectory.source (hc.mul f)).routeInto (gaussianFractionDirectory hq op)
  intro shape layer wire hs _ hw
  let w := f.comp hs
  exact .branch (hw.lt w) (.copy (((hl.comp hs).mul w).add hw))
    (.copy (((hr.comp hs).mul w).add (hw.sub w)))

end RelativizedClasses