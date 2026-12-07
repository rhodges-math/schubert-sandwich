import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.InputLayer
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.InputDirectory

/-! # Compact input-coefficient addresses for the root approximation circuit -/

namespace RelativizedClasses

open Complexity

/-- The input gate directory recovers a coefficient's field position from the block address. -/
theorem denseCoefficientDirectory {q degree width : List Bool → ℕ}
    (hq : UnaryFn q) (hd : DirectoryNat degree) (hw : DirectoryNat width) :
    LayerDirectory (fun x => denseCoefficientSchedule (q x) (degree x) (width x)) := by
  let one := DirectoryNat.constant 1
  let count := hd.add one
  let stride := hw.add one
  let S := signedInputDirectory hq
  apply (LayerDirectory.source (count.mul stride)).routeInto (S.replicate count)
  intro shape layer wire hs _ hi
  let b := stride.comp hs
  let W := S.width.comp hs
  let bit := hi.mod W
  exact .branch (bit.lt b) (.copy (((hi.div W).mul b).add bit)) (DirectoryGate.constant false)

end RelativizedClasses
