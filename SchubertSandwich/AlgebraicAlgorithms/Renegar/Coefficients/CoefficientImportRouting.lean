import SchubertSandwich.AlgebraicAlgorithms.Renegar.Coefficients.CoefficientImportAddresses

/-! # Route every literal to the original signed conversion layout -/

namespace RelativizedClasses

open PolynomialSystems

private theorem renegarCoefficientBlock_high (formula : RealQEFormula) (degree width q : ℕ)
    (fits : formula.Fits degree width)
    (row : Fin (renegarCoefficientRows (formula.shape degree width))) (bit : Fin (2 ^ q + 1))
    (high : (formula.shape degree width).coefficientStride ≤ bit.val) :
    renegarCoefficientBlock formula degree width q row bit = false := by
  rw [renegarCoefficientBlock_at]
  rcases bit with ⟨bit, bound⟩
  cases bit with
  | zero => change width + 1 ≤ 0 at high; omega
  | succ k =>
    change width + 1 ≤ k + 1 at high
    change (renegarCoefficientValue formula degree width row).natAbs.testBit k = false
    have magnitude := renegarCoefficientValue_fit formula degree width fits row
    exact Nat.testBit_lt_two_pow (magnitude.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

/-- The raw dense fields and zero padding give all conversion blocks their exact inputs. -/
theorem renegarImportCoefficientRoute_packed (formula : RealQEFormula) (degree width q : ℕ)
    (fits : formula.Fits degree width) :
    let shape := formula.shape degree width
    let source := bitSource shape.literalLength
    let signed := signedInputSchedule q
    let conversion := signed.replicate (renegarCoefficientRows shape)
    (fun wire : Fin conversion.literalCount =>
      (renegarImportCoefficientRoute shape q wire.val).eval
        (source.contents (renegarLiteralBits formula degree width) 0)) =
      signed.packBlocks (renegarCoefficientBlock formula degree width q) := by
  intro shape source signed conversion
  funext wire
  obtain ⟨row, bit, position⟩ := exists_block_address
    (show Fin (renegarCoefficientRows shape * signed.width) from wire)
  let index : Fin conversion.literalCount :=
    ⟨row.val * signed.width + bit.val, block_address_lt row bit⟩
  have wireEq : wire = index := Fin.ext position
  subst wire
  change (if index.val % signed.width < signed.literalCount ∧
      index.val % signed.width < shape.coefficientStride then
        AddressedGate.copy (renegarImportCoefficientAddress shape (index.val / signed.width)
          (index.val % signed.width))
      else .constant false).eval (source.contents (renegarLiteralBits formula degree width) 0) =
    signed.packBlocks (renegarCoefficientBlock formula degree width q) index
  simp only [index, LayerSchedule.packBlocks, block_address_div row bit, block_address_mod row bit]
  by_cases inBlock : bit.val < signed.literalCount
  · by_cases inSource : bit.val < shape.coefficientStride
    · rw [ite_eq_left ⟨inBlock, inSource⟩, dite_eq_left inBlock, AddressedGate.eval]
      exact (renegarSource_coefficient formula degree width row bit.val inSource).trans
        (renegarCoefficientBlock_at formula degree width q row ⟨bit.val, inBlock⟩).symm
    · rw [ite_eq_right (fun t => inSource t.2), dite_eq_left inBlock, AddressedGate.eval]
      exact (renegarCoefficientBlock_high formula degree width q fits row ⟨bit.val, inBlock⟩
        (Nat.le_of_not_gt inSource)).symm
  · rw [ite_eq_right (fun t => inBlock t.1), dite_eq_right inBlock]
    rfl

/-- The unchanged flags and syntax bits carried alongside conversion. -/
def renegarRetainedBits (formula : RealQEFormula) (degree width : ℕ) :
    Fin (renegarImportRetained (formula.shape degree width)) → Bool :=
  fun i =>
    let address := renegarImportMetadataAddress (formula.shape degree width) i.val
    ((formula.inputWord degree width)[address]?).getD false

/-- Physical conversion computes the packed signed blocks and preserves the metadata bank. -/
theorem renegarCoefficientImportStage_contents (formula : RealQEFormula) (degree width q : ℕ)
    (fits : formula.Fits degree width) :
    let shape := formula.shape degree width
    let signed := signedInputSchedule q
    let conversion := signed.replicate (renegarCoefficientRows shape)
    let stage := renegarCoefficientImportStage shape q
    stage.contents (renegarLiteralBits formula degree width) stage.depth =
      (conversion.carryAlong (renegarImportRetained shape)).contents
        (conversion.carryInputs
          (signed.packBlocks (renegarCoefficientBlock formula degree width q))
          (renegarRetainedBits formula degree width)) conversion.depth := by
  intro shape signed conversion stage
  rw [LayerSchedule.routeCarryAlong_contents]
  rw [renegarImportCoefficientRoute_packed formula degree width q fits]
  have metadata : (fun i : Fin (renegarImportRetained shape) =>
      (AddressedGate.copy (renegarImportMetadataAddress shape i.val)).eval
        ((bitSource shape.literalLength).contents (renegarLiteralBits formula degree width) 0)) =
      renegarRetainedBits formula degree width := by
    funext i
    exact renegarSource_contents formula degree width _
  rw [metadata]

end RelativizedClasses
