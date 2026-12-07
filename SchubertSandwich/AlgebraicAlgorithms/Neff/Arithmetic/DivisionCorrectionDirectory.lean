import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.CorrectionWord
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.PrimitiveDirs
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks

/-! # Compact descriptions of the sign tests and the final integer correction -/

namespace RelativizedClasses

open Complexity

private theorem secondDifferenceDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => secondDifferenceFrame (q x)) := by
  let n := DirectoryNat.twoPow hq
  let S := PolynomialSystems.Berkowitz.wordSubtractDirectory hq
  apply (firstDifferenceDirectory hq).routeCarryAlong S (n.add (DirectoryNat.constant 1))
  · intro shape layer wire hs _ hw
    exact .branch (hw.lt (n.comp hs)) (.copy hw) (.copy ((S.width.comp hs).add hw))
  · intro shape layer wire hs _ hw
    let w := n.comp hs
    exact .branch (hw.lt w) (.copy ((S.width.comp hs).add hw)) (.copy (w.sub
      (DirectoryNat.constant 1)))

private theorem correctionFlagsDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => correctionFlagsFrame (q x)) := by
  let n := DirectoryNat.twoPow hq
  let width := (PolynomialSystems.Berkowitz.wordSubtractDirectory hq).width
  apply (secondDifferenceDirectory hq).routeInto (LayerDirectory.source (n.add
    (DirectoryNat.constant 2)))
  intro shape layer wire hs _ hw
  let w := n.comp hs
  let W := width.comp hs
  exact .branch (hw.lt w) (.copy (W.add hw))
    (.branch (hw.eq w) (.copy (W.add w)) (.neg (w.sub (DirectoryNat.constant 1))))

/-- The test flags control the copied word of the final adder. -/
theorem correctionScheduleDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => correctionSchedule (q x)) := by
  let n := DirectoryNat.twoPow hq
  apply (correctionFlagsDirectory hq).routeInto (carryAdderDirectory hq)
  intro shape layer wire hs _ hw
  let w := n.comp hs
  exact .branch (hw.lt w) (.copy hw)
    (.branch (hw.eq w) (.disj w (w.add (DirectoryNat.constant 1))) (.copy w))

end RelativizedClasses
