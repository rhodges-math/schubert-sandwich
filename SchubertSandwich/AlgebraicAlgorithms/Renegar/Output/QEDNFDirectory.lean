import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.QEDNFSchedule

/-! # Compact connection descriptions of the padded output port -/

namespace RelativizedClasses

open PolynomialSystems Complexity

/-- All dimensions of the final output stage are given as compact shape fields. -/
structure QEDNFShapeDirectory (shape : List Bool → QEDNFShape) : Prop where
  /-- Capacity of the accepted-row bank. -/
  rowCount : DirectoryNat fun x => (shape x).rowCount
  /-- Number of derivative tests in a row. -/
  atomCount : DirectoryNat fun x => (shape x).atomCount
  /-- Number of coefficient slots per test. -/
  coefficientCount : DirectoryNat fun x => (shape x).coefficientCount
  /-- Number of stored magnitude bits per coefficient. -/
  coefficientWidth : DirectoryNat fun x => (shape x).coefficientWidth
  /-- Fixed padding factor in the output format. -/
  factor : DirectoryNat fun x => (shape x).factor
  /-- The original coefficient width. -/
  inputWidth : DirectoryNat fun x => (shape x).inputWidth

namespace QEDNFShapeDirectory

variable {shape : List Bool → QEDNFShape}

/-- Preprocessing the shape preserves all its compact fields. -/
theorem comp (h : QEDNFShapeDirectory shape) {packet : List Bool → List Bool}
    (hp : packet ∈ FP) : QEDNFShapeDirectory (shape ∘ packet) :=
  ⟨h.rowCount.comp hp, h.atomCount.comp hp, h.coefficientCount.comp hp,
    h.coefficientWidth.comp hp, h.factor.comp hp, h.inputWidth.comp hp⟩

/-- The stride of one input row. -/
theorem rowStride (h : QEDNFShapeDirectory shape) :
    DirectoryNat fun x => (shape x).rowStride :=
  (DirectoryNat.constant 1).add ((DirectoryNat.constant 2).mul h.atomCount)

/-- The coefficient bank begins at a compactly computed offset. -/
theorem rowLength (h : QEDNFShapeDirectory shape) :
    DirectoryNat fun x => (shape x).rowLength :=
  h.rowCount.mul h.rowStride

/-- The source coefficient stride is a magnitude size plus one. -/
theorem coefficientStride (h : QEDNFShapeDirectory shape) :
    DirectoryNat fun x => (shape x).coefficientStride :=
  h.coefficientWidth.add (DirectoryNat.constant 1)

/-- The output coefficient size uses the original width and padding factor. -/
theorem outputCoefficientStride (h : QEDNFShapeDirectory shape) :
    DirectoryNat fun x => (shape x).outputCoefficientStride :=
  ((h.inputWidth.add (DirectoryNat.constant 1)).mul h.factor).add (DirectoryNat.constant 1)

/-- An output atom has its tag and its dense coefficient words. -/
theorem outputAtomStride (h : QEDNFShapeDirectory shape) :
    DirectoryNat fun x => (shape x).outputAtomStride :=
  (DirectoryNat.constant 1).add ((DirectoryNat.constant 3).add
    ((h.factor.add (DirectoryNat.constant 1)).mul h.outputCoefficientStride))

/-- One row has its flag and all its padded atom slots. -/
theorem outputClauseStride (h : QEDNFShapeDirectory shape) :
    DirectoryNat fun x => (shape x).outputClauseStride :=
  (DirectoryNat.constant 1).add (h.factor.mul h.outputAtomStride)

/-- The entire output length is compact. -/
theorem outputLength (h : QEDNFShapeDirectory shape) :
    DirectoryNat fun x => (shape x).outputLength :=
  h.factor.mul h.outputClauseStride

end QEDNFShapeDirectory

private theorem qeDNFAtomGate_directory {shape : List Bool → QEDNFShape}
    (h : QEDNFShapeDirectory shape) {row atom offset : List Bool → ℕ}
    (hr : DirectoryNat row) (ha : DirectoryNat atom) (ho : DirectoryNat offset) :
    DirectoryGate fun x => qeDNFAtomGate (shape x) (row x) (atom x) (offset x) := by
  let one := DirectoryNat.constant 1
  let two := DirectoryNat.constant 2
  let four := DirectoryNat.constant 4
  let present := hr.mul h.rowStride
  let tag := DirectoryNat.branch (ho.eq two) one (DirectoryNat.constant 0)
  let sign := present.add (one.add ((two.mul ha).add tag))
  let field := ho.sub four
  let degree := field.div h.outputCoefficientStride
  let bit := field.mod h.outputCoefficientStride
  let coefficient := h.rowLength.add
    (((ha.mul h.coefficientCount).add degree).mul h.coefficientStride |>.add bit)
  exact .branch (ha.lt h.atomCount)
    (.branch (ho.eq (DirectoryNat.constant 0)) (.copy present)
      (.branch (ho.lt four) (.conj present sign)
        (.branch ((degree.lt h.coefficientCount).and (bit.lt h.coefficientStride))
          (.conj present coefficient) (DirectoryGate.constant false))))
    (DirectoryGate.constant false)

/-- The final layer needs only address arithmetic and tests on the shape fields. -/
theorem qeDNFOutputGate_directory {shape : List Bool → QEDNFShape}
    (h : QEDNFShapeDirectory shape) :
    DirectoryRouter (fun word _ wire => qeDNFOutputGate (shape word) wire) := by
  intro packet _ wire hp _ hw
  let d := h.comp hp
  let row := hw.div d.outputClauseStride
  let offset := hw.mod d.outputClauseStride
  let localOffset := offset.sub (DirectoryNat.constant 1)
  exact .branch (row.lt d.rowCount)
    (.branch (offset.eq (DirectoryNat.constant 0)) (.copy (row.mul d.rowStride))
      (qeDNFAtomGate_directory d row (localOffset.div d.outputAtomStride)
        (localOffset.mod d.outputAtomStride))) (DirectoryGate.constant false)

/-- Appending the final output stage preserves a compact directory. -/
theorem qeDNFOutputSchedule_directory {source : List Bool → LayerSchedule}
    (hs : LayerDirectory source) {shape : List Bool → QEDNFShape}
    (h : QEDNFShapeDirectory shape) :
    LayerDirectory fun x => qeDNFOutputSchedule (source x) (shape x) :=
  hs.routeInto (LayerDirectory.source h.outputLength) (qeDNFOutputGate_directory h)

end RelativizedClasses
