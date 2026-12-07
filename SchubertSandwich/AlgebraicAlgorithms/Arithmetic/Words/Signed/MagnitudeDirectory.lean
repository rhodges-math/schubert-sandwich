import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.MagnitudeSchedule
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.PrimitiveDirs

/-! # Compact descriptions of word selection and signed magnitude conversion -/

namespace RelativizedClasses

open Complexity

/-- The schedule that selects one of two words using a control bit has a polynomial-time
directory. -/
theorem wordMuxDirectory {n : List Bool → ℕ} (hn : DirectoryNat n) :
    LayerDirectory (fun x => wordMuxSchedule (n x)) := by
  let twice := (DirectoryNat.constant 2).mul hn
  let width := (DirectoryNat.constant 2).add twice
  let literal := (DirectoryNat.constant 1).add twice
  refine ⟨literal, hn, DirectoryNat.constant 3, width, ?_⟩
  intro shape layer wire hf hl hw
  let N := hn.comp hf
  let W := width.comp hf
  let N2 := twice.comp hf
  let zero := DirectoryNat.constant 0
  let one := DirectoryNat.constant 1
  let two := DirectoryNat.constant 2
  let off := two.add hw
  let load := DirectoryGate.branch (hw.eq zero) (.copy zero) (.branch (hw.eq one) (.neg zero)
    (.branch (hw.lt W) (.copy (hw.sub one)) (DirectoryGate.constant false)))
  let mask := DirectoryGate.branch (hw.lt N) (.conj zero off)
    (.branch (hw.lt N2) (.conj one off) (DirectoryGate.constant false))
  exact .branch (hl.eq zero) load (.branch (hl.eq one) mask (.disj hw (N.add hw)))

/-- The negation frame preserves the original bits beside the negated word. -/
theorem signedNegationDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => signedNegationFrame (q x)) := by
  let N := DirectoryNat.twoPow hq
  let hSub := PolynomialSystems.Berkowitz.wordSubtractDirectory hq
  apply (LayerDirectory.source N).routeInto (hSub.carryAlong N)
  intro shape layer wire hf _ hw
  let width := hSub.width.comp hf
  let n := N.comp hf
  let literals := hSub.literalCount.comp hf
  exact .branch (hw.lt width)
    (.branch (hw.lt literals)
      (.branch (hw.lt n) (DirectoryGate.constant false) (.copy (hw.sub n))) (DirectoryGate.constant
        false))
    (.copy (hw.sub width))

/-- The sign and magnitude bits share an addressed selector and two word banks. -/
theorem signedMagnitudeDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => signedMagnitudeSchedule (q x)) := by
  let N := DirectoryNat.twoPow hq
  let W := (PolynomialSystems.Berkowitz.wordSubtractDirectory hq).width
  let plus := N.add (DirectoryNat.constant 1)
  apply (signedNegationDirectory hq).routeInto (wordMuxDirectory plus)
  intro shape layer wire hf _ hw
  let n := N.comp hf
  let width := W.comp hf
  let m := plus.comp hf
  let one := DirectoryNat.constant 1
  let zero := DirectoryNat.constant 0
  let sg := width.add (n.sub one)
  let off := hw.sub one
  let localBit := off.mod m
  let k := localBit.sub one
  exact .branch (hw.eq zero) (.copy sg)
    (.branch (localBit.eq zero) (.copy sg)
      (.branch (off.lt m) (.copy k) (.copy (width.add k))))

end RelativizedClasses
