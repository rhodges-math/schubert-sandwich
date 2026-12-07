import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.CoefficientBank
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.QEDNFDirectory
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks

/-! # Compact connection descriptions for the shared output coefficient bank -/

namespace RelativizedClasses

open PolynomialSystems Complexity

/-- The coefficient addresses are compact even when the table itself is exponential. -/
theorem qeCoefficientBankSchedule_directory {source : List Bool → LayerSchedule}
    (hs : LayerDirectory source) {q : List Bool → ℕ} (hq : UnaryFn q)
    {shape : List Bool → QEDNFShape} (d : QEDNFShapeDirectory shape)
    {coefficients rows : List Bool → ℕ → AddressedGate}
    (hc : DirectoryRouter fun x _ i => coefficients x i)
    (hr : DirectoryRouter fun x _ i => rows x i) :
    LayerDirectory (fun x =>
      qeCoefficientBankSchedule (source x) (q x) (shape x) (coefficients x) (rows x)) := by
  let scalar := signedMagnitudeDirectory hq
  let count := d.atomCount.mul d.coefficientCount
  let core := scalar.replicate count
  let framed := hs.routeCarryAlong core d.rowLength hc hr
  let total := d.rowLength.add (count.mul d.coefficientStride)
  apply framed.routeInto (LayerDirectory.source total)
  intro packet _ wire hp _ hw
  let R := d.rowLength.comp hp
  let S := d.coefficientStride.comp hp
  let H := scalar.width.comp hp
  let localWire := hw.sub R
  exact .branch (hw.lt R) (.copy ((core.width.comp hp).add hw))
    (.copy (((localWire.div S).mul H).add (localWire.mod S)))

end RelativizedClasses
