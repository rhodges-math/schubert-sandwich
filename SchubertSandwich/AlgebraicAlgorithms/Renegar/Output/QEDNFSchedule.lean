import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.QEDNFBanks
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.LayerDirectory

/-! # The final padded output routing layer -/

namespace RelativizedClasses

open PolynomialSystems

/-- Gate for a field of a present or padded output atom. -/
def qeDNFAtomGate (s : QEDNFShape) (row atom offset : ℕ) : AddressedGate :=
  let present := s.presenceWire row
  if atom < s.atomCount then
    if offset = 0 then .copy present
    else if offset < 4 then
      .conj present (s.signWire row atom (if offset = 2 then 1 else 0))
    else
      let degree := (offset - 4) / s.outputCoefficientStride
      let bit := (offset - 4) % s.outputCoefficientStride
      if degree < s.coefficientCount ∧ bit < s.coefficientStride then
        .conj present (s.coefficientWire atom degree bit)
      else .constant false
  else .constant false

/-- Gate for one output row, including its leading presence bit. -/
def qeDNFClauseGate (s : QEDNFShape) (row offset : ℕ) : AddressedGate :=
  if row < s.rowCount then
    if offset = 0 then .copy (s.presenceWire row)
    else qeDNFAtomGate s row ((offset - 1) / s.outputAtomStride)
        ((offset - 1) % s.outputAtomStride)
  else .constant false

/-- Quotient and remainder recover the row and its local offset. -/
def qeDNFOutputGate (s : QEDNFShape) (wire : ℕ) : AddressedGate :=
  qeDNFClauseGate s (wire / s.outputClauseStride) (wire % s.outputClauseStride)

/-- One layer writes the required output word from the compact table and coefficient banks. -/
abbrev qeDNFOutputSchedule (source : LayerSchedule) (s : QEDNFShape) : LayerSchedule :=
  source.routeInto (bitSource s.outputLength) (qeDNFOutputGate s)

/-- The routing stage costs one layer and at most the width of the two adjacent arrays. -/
theorem qeDNFOutputSchedule_size (source : LayerSchedule) (s : QEDNFShape) :
    (qeDNFOutputSchedule source s).literalCount = source.literalCount ∧
    (qeDNFOutputSchedule source s).resultCount = s.outputLength ∧
    (qeDNFOutputSchedule source s).depth = source.depth + 1 ∧
    (qeDNFOutputSchedule source s).width = max source.width s.outputLength := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end RelativizedClasses
