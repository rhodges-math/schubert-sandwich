import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.DivisionPowerDirectory
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Geometric.GuessFrame
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.PrimitiveDirs

/-! # Descriptions of the carried registers in the scaled reciprocal calculation -/

namespace RelativizedClasses

open Complexity

/-- The exact power sum feeds one product and one sign-extended shift. -/
theorem divisionGuessDirectory {q scale terms : List Bool → ℕ}
    (hq : UnaryFn q) (hs : DirectoryNat scale) (ht : DirectoryNat terms) :
    LayerDirectory (fun x => divisionGuessFrame (q x) (scale x) (terms x)) := by
  let n := DirectoryNat.twoPow hq
  apply (divisionNumeratorDirectory hq hs ht).routeCarryAlong (LayerDirectory.source n)
    ((DirectoryNat.constant 2).mul n)
  · intro shape layer wire hf _ hw
    let shift := (hs.mul ht).comp hf
    let sign := (n.comp hf).sub (DirectoryNat.constant 1)
    exact (DirectoryGate.copy ((shift.add hw).min sign)).equal fun _ => by
      simp only [signedRightShiftGate, Nat.zero_add]
  · intro shape layer wire hf _ hw
    exact .copy (((productDirectory hq).width.comp hf).add hw)

end RelativizedClasses
