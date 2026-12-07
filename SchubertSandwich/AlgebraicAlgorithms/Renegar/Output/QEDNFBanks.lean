import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.IndexedSignVectorDNF
import SchubertSandwich.PolynomialSystems.DecoderEncoding.QEOutputLayout

/-! # Shared coefficient words and accepted sign rows for the final output -/

namespace PolynomialSystems

/-- The accepted rows and the derivative polynomials have independent bank capacities. -/
structure QEDNFShape where
  /-- Number of row slots in the compacted table. -/
  rowCount : ℕ
  /-- Number of derivative tests in one row. -/
  atomCount : ℕ
  /-- Number of coefficient words for each derivative polynomial. -/
  coefficientCount : ℕ
  /-- Number of magnitude bits per coefficient word. -/
  coefficientWidth : ℕ
  /-- The common clause, atom, and degree bound for the final word. -/
  factor : ℕ
  /-- The original input width that fixes the final output coefficient width. -/
  inputWidth : ℕ

namespace QEDNFShape

/-- One presence bit, then two sign bits per atom. -/
def rowStride (s : QEDNFShape) : ℕ := 1 + 2 * s.atomCount

/-- Coefficient words follow the entire row bank. -/
def rowLength (s : QEDNFShape) : ℕ := s.rowCount * s.rowStride

/-- A sign bit precedes the magnitude of each coefficient. -/
def coefficientStride (s : QEDNFShape) : ℕ := s.coefficientWidth + 1

/-- The source rows and coefficient words together occupy a dense prefix. -/
def bankLength (s : QEDNFShape) : ℕ :=
  s.rowLength + s.atomCount * s.coefficientCount * s.coefficientStride

/-- The row presence flag's location in the source. -/
def presenceWire (s : QEDNFShape) (row : ℕ) : ℕ := row * s.rowStride

/-- Address the positive flag at offset zero and the zero flag at offset one. -/
def signWire (s : QEDNFShape) (row atom flag : ℕ) : ℕ :=
  s.presenceWire row + (1 + (2 * atom + flag))

/-- Coefficient words are shared by all output rows. -/
def coefficientWire (s : QEDNFShape) (atom degree bit : ℕ) : ℕ :=
  s.rowLength + ((atom * s.coefficientCount + degree) * s.coefficientStride + bit)

/-- Width of one output coefficient, including its sign bit. -/
def outputCoefficientStride (s : QEDNFShape) : ℕ := (s.inputWidth + 1) * s.factor + 1

/-- Width of an output atom record. -/
def outputAtomStride (s : QEDNFShape) : ℕ := qeOutputAtomStride s.factor s.inputWidth

/-- Width of an output clause record. -/
def outputClauseStride (s : QEDNFShape) : ℕ := qeOutputClauseStride s.factor s.inputWidth

/-- Size of the complete fixed-width output word. -/
def outputLength (s : QEDNFShape) : ℕ := s.factor * s.outputClauseStride

/-- Each output row and its padding have the prescribed count of bits. -/
theorem outputLength_eq (s : QEDNFShape) (output : RealQEOutput) :
    (output.outputWord s.factor s.inputWidth).length = s.outputLength :=
  output.outputWord_length_clauseStride _ _

end QEDNFShape

/-- Read correctness for one table and its shared derivative coefficients at a circuit boundary. -/
structure QEDNFBanks (s : QEDNFShape) (read : ℕ → Bool)
    (p : Fin s.atomCount → Polynomial ℤ) (rows : List (Fin s.atomCount → SignType)) : Prop where
  /-- The compacted rows have a fixed capacity. -/
  rowBound : rows.length ≤ s.rowCount
  /-- Read the occupancy marker for any row slot. -/
  presence : ∀ row : Fin s.rowCount, read (s.presenceWire row.val) = (rows[row.val]?).isSome
  /-- Two flags suffice to encode the three real signs. -/
  sign : ∀ (row : Fin s.rowCount) (atom : Fin s.atomCount) (r : Fin s.atomCount → SignType),
    rows[row.val]? = some r →
    read (s.signWire row.val atom.val 0) = decide (r atom = .pos) ∧
    read (s.signWire row.val atom.val 1) = decide (r atom = .zero)
  /-- Read a stored coefficient word bit. -/
  coefficient : ∀ (atom : Fin s.atomCount) (degree : Fin s.coefficientCount)
    (bit : Fin s.coefficientStride),
    read (s.coefficientWire atom.val degree.val bit.val) =
      signedCoefficientBit ((p atom).coeff degree.val) bit.val
  /-- Coefficients above the bank's degree capacity are zero. -/
  degreeBound : ∀ (atom : Fin s.atomCount) (degree : ℕ), s.coefficientCount ≤ degree →
    (p atom).coeff degree = 0
  /-- Higher magnitude bits of every stored coefficient are zero. -/
  magnitudeBound : ∀ (atom : Fin s.atomCount) (degree : ℕ),
    ((p atom).coeff degree).natAbs < 2 ^ s.coefficientWidth

end PolynomialSystems
