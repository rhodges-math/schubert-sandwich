import SchubertSandwich.AlgebraicAlgorithms.Renegar.Coefficients.InitRadixCorrect

/-! # The normalized initial coefficient bank -/

namespace RelativizedClasses

open PolynomialSystems

/-- Each atom has a fixed number of contiguous modular coefficient words. -/
def renegarInitAtomWidth (slotPower wordPower : ℕ) : ℕ :=
  2 ^ slotPower * 2 ^ wordPower

/-- The normalized coefficient bank precedes the retained sign and syntax bits. -/
def renegarInitCoefficientBits (shape : RealQEShape) (slotPower wordPower : ℕ) : ℕ :=
  shape.atomCount * renegarInitAtomWidth slotPower wordPower

/-- The complete output width includes the unchanged metadata suffix. -/
def renegarInitResultCount (shape : RealQEShape) (slotPower wordPower : ℕ) : ℕ :=
  renegarInitCoefficientBits shape slotPower wordPower + renegarImportRetained shape

/-- Embed one position of an atom's coefficient prefix in the complete output. -/
def renegarInitAtomBitIndex (shape : RealQEShape) (slotPower wordPower : ℕ)
    (atom : Fin shape.atomCount) (address : Fin (renegarInitAtomWidth slotPower wordPower)) :
    Fin (renegarInitResultCount shape slotPower wordPower) :=
  ⟨atom.val * renegarInitAtomWidth slotPower wordPower + address.val,
    (block_address_lt atom address).trans_le (Nat.le_add_right _ _)⟩

/-- A coefficient word occupies its dense slot in the appropriate atom block. -/
def renegarInitCoefficientIndex (shape : RealQEShape) (slotPower wordPower : ℕ)
    (atom : Fin shape.atomCount) (slot : Fin (2 ^ slotPower)) (bit : Fin (2 ^ wordPower)) :
    Fin (renegarInitResultCount shape slotPower wordPower) :=
  renegarInitAtomBitIndex shape slotPower wordPower atom
    ⟨slot.val * 2 ^ wordPower + bit.val, block_address_lt slot bit⟩

/-- The original sign tags and syntax remain contiguous after the normalized coefficients. -/
def renegarInitMetadataIndex (shape : RealQEShape) (slotPower wordPower : ℕ)
    (bit : Fin (renegarImportRetained shape)) : Fin (renegarInitResultCount shape slotPower
      wordPower) :=
  ⟨renegarInitCoefficientBits shape slotPower wordPower + bit.val, Nat.add_lt_add_left bit.isLt _⟩

/-- Route valid destination coefficients from their old radix, put zero in the
unused slots, and copy the entire metadata suffix. -/
def renegarInitRoute (shape : RealQEShape) (slotPower wordPower radix wire : ℕ) : AddressedGate :=
  let words := renegarInitAtomWidth slotPower wordPower
  let coeffWidth := renegarInitCoefficientBits shape slotPower wordPower
  let wordWidth := 2 ^ wordPower
  if wire < coeffWidth then
    let atom := wire / words
    let offset := wire % words
    let slot := offset / wordWidth
    let dim := quantifiedVariableCount shape.blocks + 1
    if renegarInitSlotActive dim shape.degreeBound radix slot then
      let old := radixExponent (shape.degreeBound + 1) (exponentAtAddress (n := dim) radix slot)
      .copy ((atom * shape.coefficientCount + old) * wordWidth + offset % wordWidth)
    else .constant false
  else .copy (renegarCoefficientRows shape * wordWidth + (wire - coeffWidth))

/-- Readdress all imported coefficients in a single parallel routing layer. -/
abbrev renegarInitSchedule (shape : RealQEShape) (slotPower wordPower radix : ℕ) : LayerSchedule :=
  (renegarCoefficientImportSchedule shape wordPower).routeInto
    (bitSource (renegarInitResultCount shape slotPower wordPower))
    (renegarInitRoute shape slotPower wordPower radix)

/-- The normalization adds only one layer after the signed input conversion. -/
theorem renegarInitSchedule_depth_fromImport
    (shape : RealQEShape) (slotPower wordPower radix : ℕ) :
    (renegarInitSchedule shape slotPower wordPower radix).depth =
      (renegarCoefficientImportSchedule shape wordPower).depth + 1 := rfl

end RelativizedClasses
