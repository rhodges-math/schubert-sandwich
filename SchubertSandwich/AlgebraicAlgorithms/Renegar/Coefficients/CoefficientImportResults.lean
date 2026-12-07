import SchubertSandwich.AlgebraicAlgorithms.Renegar.Coefficients.CoefficientImportRouting

/-! # Exact modular words, sign tests, and syntax from the Renegar loader -/

namespace RelativizedClasses

open PolynomialSystems

/-- Each loaded word has one contiguous output block of width 2^q. -/
def renegarCoefficientIndex (shape : RealQEShape) (q : ℕ)
    (row : Fin (renegarCoefficientRows shape)) (bit : Fin (2 ^ q)) :
    Fin (renegarImportResultCount shape q) :=
  ⟨row.val * 2 ^ q + bit.val, (block_address_lt row bit).trans_le (Nat.le_add_right _ _)⟩

/-- The exact retained data follow the coefficient prefix. -/
def renegarMetadataIndex (shape : RealQEShape) (q : ℕ) (bit : Fin (renegarImportRetained shape)) :
    Fin (renegarImportResultCount shape q) :=
  ⟨renegarCoefficientRows shape * 2 ^ q + bit.val, Nat.add_lt_add_left bit.isLt _⟩

/-- The coefficient bank returns the exact modular value at every flattened row. -/
theorem renegarCoefficientImportSchedule_row (formula : RealQEFormula) (degree width q : ℕ)
    (fits : formula.Fits degree width)
    (row : Fin (renegarCoefficientRows (formula.shape degree width))) (bit : Fin (2 ^ q)) :
    let shape := formula.shape degree width
    (renegarCoefficientImportSchedule shape q).circuit.eval (renegarLiteralBits formula
      degree width)
      (renegarCoefficientIndex shape q row bit) =
      modularBit (renegarCoefficientValue formula degree width row : ZMod (2 ^ (2 ^ q))) bit := by
  intro shape
  let signed := signedInputSchedule q
  let conversion := signed.replicate (renegarCoefficientRows shape)
  let stage := renegarCoefficientImportStage shape q
  let packed := signed.packBlocks (renegarCoefficientBlock formula degree width q)
  let kept := renegarRetainedBits formula degree width
  have index : row.val * 2 ^ q + bit.val < renegarCoefficientRows shape * 2 ^ q :=
    block_address_lt row bit
  have gather : renegarImportGather shape q (renegarCoefficientIndex shape q row bit).val =
      .copy (row.val * signed.width + bit.val) := by
    change (if row.val * 2 ^ q + bit.val < renegarCoefficientRows shape * 2 ^ q then
      AddressedGate.copy ((row.val * 2 ^ q + bit.val) / 2 ^ q * signed.width +
        (row.val * 2 ^ q + bit.val) % 2 ^ q)
    else .copy (renegarCoefficientRows shape * signed.width +
      (row.val * 2 ^ q + bit.val - renegarCoefficientRows shape * 2 ^ q))) = _
    rw [ite_eq_left index, block_address_div row bit, block_address_mod row bit]
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents]
  change (renegarImportGather shape q (renegarCoefficientIndex shape q row bit).val).eval
    (stage.contents (renegarLiteralBits formula degree width) stage.depth) = _
  rw [gather, AddressedGate.eval, renegarCoefficientImportStage_contents formula degree
    width q fits]
  let localBit := bit.castLE signed.resultCount_le
  have within : row.val * signed.width + bit.val < conversion.width :=
    block_address_lt row localBit
  rw [conversion.carryAlong_core packed kept within]
  change conversion.contents packed signed.depth (row.val * signed.width + localBit.val) = _
  rw [signed.replicate_contents]
  change signed.contents (renegarCoefficientBlock formula degree width q row) signed.depth
    bit.val = _
  rw [← signed.eval_eq_contents _ bit]
  exact signedInputSchedule_eval (renegarCoefficientValue formula degree width row) bit

/-- Each atom's indexed monomial is read at its consecutive little-endian word. -/
theorem renegarCoefficientImportSchedule_coeff (formula : RealQEFormula) (degree width q : ℕ)
    (fits : formula.Fits degree width) (atom : Fin formula.atomCount)
    (monomial : Fin (formula.shape degree width).coefficientCount) (bit : Fin (2 ^ q)) :
    let shape := formula.shape degree width
    (renegarCoefficientImportSchedule shape q).circuit.eval (renegarLiteralBits formula
      degree width)
      (renegarCoefficientIndex shape q (renegarCoefficientRow shape atom monomial) bit) =
      modularBit (formula.denseCoefficient degree atom monomial.val : ZMod (2 ^ (2 ^ q))) bit := by
  intro shape
  let row := renegarCoefficientRow shape atom monomial
  have value : renegarCoefficientValue formula degree width row =
      formula.denseCoefficient degree atom monomial.val := by
    change formula.denseCoefficient degree (renegarRowAtom shape (renegarCoefficientRow shape
      atom monomial))
      (renegarRowMonomial shape (renegarCoefficientRow shape atom monomial)).val = _
    rw [renegarRowAtom_at shape atom monomial, renegarRowMonomial_at shape atom monomial]
  rw [renegarCoefficientImportSchedule_row formula degree width q fits, value]
/-- The retained data are copied bit for bit past the coefficient prefix. -/
theorem renegarImport_metadata (formula : RealQEFormula) (degree width q : ℕ)
    (fits : formula.Fits degree width) (bit : Fin (renegarImportRetained (formula.shape
      degree width))) :
    let shape := formula.shape degree width
    (renegarCoefficientImportSchedule shape q).circuit.eval (renegarLiteralBits formula
      degree width)
      (renegarMetadataIndex shape q bit) = renegarRetainedBits formula degree width bit := by
  intro shape
  let stage := renegarCoefficientImportStage shape q
  let signed := signedInputSchedule q
  let conversion := signed.replicate (renegarCoefficientRows shape)
  let wordCount := renegarCoefficientRows shape * 2 ^ q
  have outside : ¬ wordCount + bit.val < wordCount := by omega
  have gather : renegarImportGather shape q (renegarMetadataIndex shape q bit).val =
      .copy (conversion.width + bit.val) := by
    change (if wordCount + bit.val < wordCount then
      AddressedGate.copy ((wordCount + bit.val) / 2 ^ q * signed.width + (wordCount +
        bit.val) % 2 ^ q)
    else .copy (conversion.width + (wordCount + bit.val - wordCount))) = _
    rw [ite_eq_right outside, Nat.add_sub_cancel_left]
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents]
  change (renegarImportGather shape q (renegarMetadataIndex shape q bit).val).eval
    (stage.contents (renegarLiteralBits formula degree width) stage.depth) = _
  rw [gather, AddressedGate.eval, renegarCoefficientImportStage_contents formula degree
    width q fits]
  exact LayerSchedule.carryAlong_retained _ _ _ le_rfl bit
end RelativizedClasses
