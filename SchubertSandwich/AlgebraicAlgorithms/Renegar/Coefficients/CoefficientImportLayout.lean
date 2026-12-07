import SchubertSandwich.PolynomialSystems.DecoderEncoding.QELiteralAddressRead
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.WordImport

/-! # Layout and encoding of the Renegar coefficient import bank -/

namespace RelativizedClasses

open PolynomialSystems

/-- The coefficient rows are dense monomial slots within successive atoms. -/
def renegarCoefficientRows (shape : RealQEShape) : ℕ :=
  shape.atomCount * shape.coefficientCount

/-- Three relation bits per atom precede the unchanged prefix syntax word. -/
def renegarImportRetained (shape : RealQEShape) : ℕ :=
  shape.atomCount * 3 + shape.formulaSize * shape.nodeStride

/-- The output has a modular word per dense coefficient, then the retained metadata. -/
def renegarImportResultCount (shape : RealQEShape) (q : ℕ) : ℕ :=
  renegarCoefficientRows shape * 2 ^ q + renegarImportRetained shape

/-- The row of one dense atom/monomial pair. -/
def renegarCoefficientRow (shape : RealQEShape) (atom : Fin shape.atomCount)
    (monomial : Fin shape.coefficientCount) : Fin (renegarCoefficientRows shape) :=
  ⟨atom.val * shape.coefficientCount + monomial.val, block_address_lt atom monomial⟩

/-- A retained metadata address in the original input word. -/
def renegarImportMetadataAddress (shape : RealQEShape) (address : ℕ) : ℕ :=
  if address < shape.atomCount * 3 then address / 3 * shape.atomStride + address % 3
  else shape.denseLength + (address - shape.atomCount * 3)

/-- A sign or magnitude bit in the input word, in its original atom/monomial arrangement. -/
def renegarImportCoefficientAddress (shape : RealQEShape) (row bit : ℕ) : ℕ :=
  row / shape.coefficientCount * shape.atomStride +
    (3 + row % shape.coefficientCount * shape.coefficientStride + bit)

/-- Load one sign and the low magnitude digits into each modular conversion block. -/
def renegarImportCoefficientRoute (shape : RealQEShape) (q wire : ℕ) : AddressedGate :=
  let original := signedInputSchedule q
  let bit := wire % original.width
  if bit < original.literalCount ∧ bit < shape.coefficientStride then
    .copy (renegarImportCoefficientAddress shape (wire / original.width) bit)
  else .constant false

/-- Gather the result prefixes of the conversion blocks, and then the retained regions. -/
def renegarImportGather (shape : RealQEShape) (q wire : ℕ) : AddressedGate :=
  let rows := renegarCoefficientRows shape
  let n := 2 ^ q
  let W := (signedInputSchedule q).width
  if wire < rows * n then .copy (wire / n * W + wire % n)
  else .copy (rows * W + (wire - rows * n))

/-- The conversion preserves the original relation tags and the complete syntax suffix. -/
abbrev renegarCoefficientImportStage (shape : RealQEShape) (q : ℕ) : LayerSchedule :=
  let conversion := (signedInputSchedule q).replicate (renegarCoefficientRows shape)
  (bitSource shape.literalLength).routeInto (conversion.carryAlong (renegarImportRetained shape))
    (conversion.carryRoute (renegarImportCoefficientRoute shape q)
      (fun i => .copy (renegarImportMetadataAddress shape i)))

/-- Import every signed coefficient modulo a common power of two. -/
abbrev renegarCoefficientImportSchedule (shape : RealQEShape) (q : ℕ) : LayerSchedule :=
  (renegarCoefficientImportStage shape q).routeInto (bitSource (renegarImportResultCount shape q))
    (renegarImportGather shape q)

/-- The circuit reads the exact dense literal tape. -/
def renegarLiteralBits (formula : RealQEFormula) (degree width : ℕ) :
    Fin (formula.shape degree width).literalLength → Bool :=
  fun i => ((formula.inputWord degree width)[i.val]?).getD false

end RelativizedClasses
