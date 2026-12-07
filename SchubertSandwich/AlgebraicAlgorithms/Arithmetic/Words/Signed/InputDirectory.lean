import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.WordImport
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.MagnitudeDirectory
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks

/-! # The compact directory for importing signed-modular words -/

namespace RelativizedClasses

open Complexity

private theorem signedInputFrameDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => signedInputFrame (q x)) := by
  let n := DirectoryNat.twoPow hq
  let one := DirectoryNat.constant 1
  apply (LayerDirectory.source (n.add one)).routeCarryAlong (signedNegationDirectory hq) one
  · intro shape layer wire hs _ hw
    exact .copy (hw.add one)
  · intro shape layer wire hs _ hw
    exact .copy (DirectoryNat.constant 0)

/-- Convert one sign flag and magnitude to an exact modular word. -/
theorem signedInputDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => signedInputSchedule (q x)) := by
  let n := DirectoryNat.twoPow hq
  have negate := signedNegationDirectory hq
  apply (signedInputFrameDirectory hq).routeInto (wordMuxDirectory n)
  intro shape layer wire hs _ hw
  let one := DirectoryNat.constant 1
  let w := n.comp hs
  let bit := hw.sub one
  exact .branch (hw.eq (DirectoryNat.constant 0)) (.copy (negate.width.comp hs))
    (.branch (bit.lt w) (.copy bit)
      (.copy (((PolynomialSystems.Berkowitz.wordSubtractDirectory hq).width.comp hs).add
        (bit.sub w))))

end RelativizedClasses
