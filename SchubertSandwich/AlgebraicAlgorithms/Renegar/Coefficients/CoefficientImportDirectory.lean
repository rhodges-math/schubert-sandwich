import SchubertSandwich.AlgebraicAlgorithms.Renegar.Coefficients.CoefficientImportLayout
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.InputDirectory

/-! # The compact directory for the signed coefficient import bank -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- A compact shape directory suffices to route all literal fields and gather the converted
words. -/
theorem renegarCoefficientImportDirectory {shape : List Bool → RealQEShape} {q : List Bool → ℕ}
    (hq : UnaryFn q) (ha : DirectoryNat fun x => (shape x).atomCount)
    (hm : DirectoryNat fun x => (shape x).coefficientCount)
    (hc : DirectoryNat fun x => (shape x).coefficientWidth)
    (hs : DirectoryNat fun x => (shape x).formulaSize * (shape x).nodeStride) :
    LayerDirectory (fun x => renegarCoefficientImportSchedule (shape x) (q x)) := by
  let one := DirectoryNat.constant 1
  let three := DirectoryNat.constant 3
  let n := DirectoryNat.twoPow hq
  let stride := hc.add one
  let atomStride := three.add (hm.mul stride)
  let dense := ha.mul atomStride
  let signs := ha.mul three
  let kept := signs.add hs
  let rows := ha.mul hm
  let words := rows.mul n
  let signed := signedInputDirectory hq
  have conversion : LayerDirectory (fun x => renegarCoefficientImportStage (shape x) (q x)) := by
    apply (LayerDirectory.source (dense.add hs)).routeCarryAlong (signed.replicate rows) kept
    · intro packet layer wire hp _ hw
      let W := signed.width.comp hp
      let bit := hw.mod W
      let m := hm.comp hp
      let row := hw.div W
      let offset := three.add ((row.mod m).mul (stride.comp hp))
      let address := (((row.div m).mul (atomStride.comp hp)).add (offset.add bit))
      exact .branch ((bit.lt (signed.literalCount.comp hp)).and (bit.lt (stride.comp hp)))
        (.copy address) (DirectoryGate.constant false)
    · intro packet layer wire hp _ hw
      let signCount := signs.comp hp
      let relation := ((hw.div three).mul (atomStride.comp hp)).add (hw.mod three)
      let syntaxAddress := (dense.comp hp).add (hw.sub signCount)
      exact .copy (DirectoryNat.branch (hw.lt signCount) relation syntaxAddress)
  apply conversion.routeInto (LayerDirectory.source (words.add kept))
  intro packet layer wire hp _ hw
  let n' := n.comp hp
  let W := signed.width.comp hp
  let wordCount := words.comp hp
  let coefficient := ((hw.div n').mul W).add (hw.mod n')
  let metadata := ((rows.comp hp).mul W).add (hw.sub wordCount)
  exact .branch (hw.lt wordCount) (.copy coefficient) (.copy metadata)

end RelativizedClasses
