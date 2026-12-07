import SchubertSandwich.AlgebraicAlgorithms.Renegar.Coefficients.InitLayout

/-! # Coefficients and metadata in the normalized initial Renegar bank -/

namespace RelativizedClasses

open PolynomialSystems

private theorem renegarInitRoute_coefficient (shape : RealQEShape) (q w radix : ℕ)
    (atom : Fin shape.atomCount) (slot : Fin (2 ^ q)) (bit : Fin (2 ^ w)) :
    let dim := quantifiedVariableCount shape.blocks + 1
    renegarInitRoute shape q w radix (renegarInitCoefficientIndex shape q w atom slot bit).val =
      if renegarInitSlotActive dim shape.degreeBound radix slot.val then
        .copy ((atom.val * shape.coefficientCount +
          radixExponent (shape.degreeBound + 1) (exponentAtAddress (n := dim) radix slot.val)) *
          2 ^ w + bit.val)
      else .constant false := by
  let offset : Fin (renegarInitAtomWidth q w) := ⟨slot.val * 2 ^ w + bit.val,
    block_address_lt slot bit⟩
  have inside : atom.val * renegarInitAtomWidth q w + offset.val <
      renegarInitCoefficientBits shape q w := block_address_lt atom offset
  change renegarInitRoute shape q w radix
    (atom.val * renegarInitAtomWidth q w + offset.val) = _
  unfold renegarInitRoute
  dsimp only
  rw [ite_eq_left inside, block_address_div atom offset, block_address_mod atom offset]
  dsimp only [offset]
  rw [block_address_div slot bit, block_address_mod slot bit]

/-- Every normalized coefficient equals the destination radix polynomial,
including zero coefficients and slots outside the dense radix array. -/
theorem renegarInitSchedule_coeff (formula : RealQEFormula) (degree width q w radix : ℕ)
    (fits : formula.Fits degree width) (radixTwo : 1 < radix) (radixLarge : degree < radix)
    (atom : Fin formula.atomCount) (slot : Fin (2 ^ q)) (bit : Fin (2 ^ w)) :
    let shape := formula.shape degree width
    (renegarInitSchedule shape q w radix).circuit.eval (renegarLiteralBits formula degree width)
      (renegarInitCoefficientIndex shape q w atom slot bit) =
      modularBit ((radixPolynomial radix (formula.polynomial atom)).coeff slot.val :
        ZMod (2 ^ (2 ^ w))) bit := by
  intro shape
  let importBank := renegarCoefficientImportSchedule shape w
  let literals := renegarLiteralBits formula degree width
  let dim := quantifiedVariableCount shape.blocks + 1
  have coefficient := renegarInitRadix_coeff (formula.polynomial atom) (address := slot.val)
    (fits.1 atom) radixTwo radixLarge
  change (renegarInitSchedule shape q w radix).circuit.eval literals _ = _
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents]
  change (renegarInitRoute shape q w radix (renegarInitCoefficientIndex shape q w atom slot
    bit).val).eval
    (importBank.contents literals importBank.depth) = _
  rw [renegarInitRoute_coefficient shape q w radix atom slot bit, coefficient]
  by_cases active : renegarInitSlotActive (quantifiedVariableCount formula.blocks + 1)
      degree radix slot.val
  · have applies : renegarInitSlotActive (quantifiedVariableCount shape.blocks + 1)
        shape.degreeBound radix slot.val := active
    rw [ite_eq_left applies, ite_eq_left active, AddressedGate.eval]
    let old : Fin shape.coefficientCount :=
      ⟨radixExponent (degree + 1) (exponentAtAddress (n := dim) radix slot.val),
        renegarInitRadixAddress_lt active⟩
    change importBank.contents literals importBank.depth
      (renegarCoefficientIndex shape w (renegarCoefficientRow shape atom old) bit).val = _
    rw [← importBank.eval_eq_contents literals, renegarCoefficientImportSchedule_radix formula
      degree width w
      fits atom old bit]
    rfl
  · have skips : ¬ renegarInitSlotActive (quantifiedVariableCount shape.blocks + 1)
        shape.degreeBound radix slot.val := active
    rw [ite_eq_right skips, ite_eq_right active, AddressedGate.eval]
    simp [modularBit]

/-- Normalization copies every metadata bit from its original position. -/
theorem renegarInitSchedule_metadata (formula : RealQEFormula) (degree width q w radix : ℕ)
    (bit : Fin (renegarImportRetained (formula.shape degree width))) :
    let shape := formula.shape degree width
    (renegarInitSchedule shape q w radix).circuit.eval (renegarLiteralBits formula degree width)
      (renegarInitMetadataIndex shape q w bit) =
    (renegarCoefficientImportSchedule shape w).circuit.eval (renegarLiteralBits formula
      degree width)
      (renegarMetadataIndex shape w bit) := by
  intro shape
  let importBank := renegarCoefficientImportSchedule shape w
  let literals := renegarLiteralBits formula degree width
  let count := renegarInitCoefficientBits shape q w
  have outside : ¬ count + bit.val < count := by omega
  have copy : renegarInitRoute shape q w radix (renegarInitMetadataIndex shape q w bit).val =
      .copy (renegarMetadataIndex shape w bit).val := by
    change renegarInitRoute shape q w radix (count + bit.val) = _
    unfold renegarInitRoute
    dsimp only
    rw [ite_eq_right outside, Nat.add_sub_cancel_left]
    rfl
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents, bitSource_contents]
  change (renegarInitRoute shape q w radix (renegarInitMetadataIndex shape q w bit).val).eval
    (importBank.contents literals importBank.depth) = _
  rw [copy, AddressedGate.eval]
  exact (importBank.eval_eq_contents literals (renegarMetadataIndex shape w bit)).symm

/-- The normalized metadata bank reproduces the signed importer's input fields. -/
theorem renegarInitSchedule_retained (formula : RealQEFormula) (degree width q w radix : ℕ)
    (fits : formula.Fits degree width)
    (bit : Fin (renegarImportRetained (formula.shape degree width))) :
    let shape := formula.shape degree width
    (renegarInitSchedule shape q w radix).circuit.eval (renegarLiteralBits formula degree width)
      (renegarInitMetadataIndex shape q w bit) = renegarRetainedBits formula degree width bit := by
  intro shape
  exact (renegarInitSchedule_metadata formula degree width q w radix bit).trans
    (renegarImport_metadata formula degree width w fits bit)

end RelativizedClasses
