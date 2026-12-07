import SchubertSandwich.AlgebraicAlgorithms.Algebra.Readout.DyadicOutputArray
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.DivisionDirectory
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.MagnitudeDirectory

/-! # Compact indices for the final dyadic coordinate bits -/

namespace RelativizedClasses

open Complexity

/-- Both parts of the scalar output circuit use the existing compact arithmetic directories. -/
theorem dyadicSignedOutputDirectory {q width precision : List Bool → ℕ}
    (hq : UnaryFn q) (hw : DirectoryNat width) (hp : DirectoryNat precision) :
    LayerDirectory (fun x => dyadicSignedOutputSchedule (q x) (width x) (precision x)) :=
  (scaledFloorDirectory hq hw hp).routeInto (signedMagnitudeDirectory hq) (fun _ _ hh => .copy hh)

/-- Select the row and the sign-or-magnitude bit using compact quotient and remainder. -/
theorem dyadicOutputDirectory {q width precision count bits : List Bool → ℕ}
    (hq : UnaryFn q) (hw : DirectoryNat width) (hp : DirectoryNat precision)
    (hc : DirectoryNat count) (hb : DirectoryNat bits) :
    LayerDirectory (fun x => dyadicOutputArray (q x) (width x) (precision x) (count x)
      (bits x)) := by
  let two := DirectoryNat.constant 2
  let b := hb.add (DirectoryNat.constant 1)
  let n := two.mul hc
  let S := dyadicSignedOutputDirectory hq hw (hp.add two)
  apply (S.replicate n).routeInto (LayerDirectory.source (n.mul b))
  intro shape layer wire hs _ hi
  let stride := b.comp hs
  exact .copy (((hi.div stride).mul (S.width.comp hs)).add (hi.mod stride))

end RelativizedClasses
