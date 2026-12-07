import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.ConvolutionDirectory
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.PolynomialPower
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Balanced.BankDirectory

/-! # Compact instruction descriptions for Gaussian products and powers -/

namespace RelativizedClasses

open Complexity

private theorem gaussianProductDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => gaussianConvolutionProducts (q x)) := by
  let n := DirectoryNat.twoPow hq
  let words := n.mul n
  let double := DirectoryNat.constant 2
  let four := DirectoryNat.constant 4
  let C := convolutionSeparatedDirectory hq
  apply (LayerDirectory.source (double.mul (double.mul words))).routeInto (C.replicate four)
  intro shape layer wire hs _ hw
  let W := C.width.comp hs
  let bits := words.comp hs
  let slot := hw.div W
  let k := hw.mod W
  exact .branch (k.lt bits) (.copy (((slot.div double).mul bits).add k))
    (.branch (k.lt (double.mul bits))
      (.copy (((double.mul bits).add ((slot.mod double).mul bits)).add (k.sub bits)))
      (DirectoryGate.constant false))

private theorem gaussianCombineRouter {q : List Bool → ℕ} (hq : UnaryFn q) :
    DirectoryRouter (fun shape _ wire => gaussianCombineRoute (q shape) wire) := by
  intro shape layer wire hs _ hw
  let n := (DirectoryNat.twoPow hq).comp hs
  let A := (carryAdderDirectory hq).width.comp hs
  let C := (convolutionSeparatedDirectory hq).width.comp hs
  let b := hw.div A
  let k := hw.mod A
  let arm := DirectoryNat.branch (n.le b)
    (DirectoryNat.branch (n.le k) (DirectoryNat.constant 2) (DirectoryNat.constant 1))
    (DirectoryNat.branch (n.le k) (DirectoryNat.constant 3) (DirectoryNat.constant 0))
  let address := (arm.mul C).add (((b.mod n).mul n).add (k.mod n))
  have h := DirectoryGate.branch (k.lt ((DirectoryNat.constant 2).mul n))
    (DirectoryGate.branch ((n.le b).not.and (k.lt n)) (.neg address) (.copy address))
    (DirectoryGate.constant false)
  apply h.equal
  intro x
  by_cases hb : 2 ^ q (shape x) ≤ wire x / (carryAdderSchedule (q (shape x))).width <;>
    by_cases hk : 2 ^ q (shape x) ≤ wire x % (carryAdderSchedule (q (shape x))).width <;>
    simp [gaussianCombineRoute, gaussianCombineArm, gaussianCombineImag, hb, hk]

private theorem gaussianCombineDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => gaussianCombineStage (q x)) := by
  let n := DirectoryNat.twoPow hq
  let blocks := (DirectoryNat.constant 2).mul n
  let A := carryAdderDirectory hq
  apply ((gaussianProductDirectory hq).routeInto (A.replicate blocks) (gaussianCombineRouter
    hq)).routeInto
    (LayerDirectory.source (blocks.mul A.width))
  intro shape layer wire hs _ hw
  let w := A.width.comp hs
  let d := n.comp hs
  exact (DirectoryGate.branch (d.le (hw.div w)) (.copy hw) (.neg hw)).equal (fun x => by
    simp [gaussianCombineFinalRoute, gaussianCombineImag])

/-- Both components of a convolution are computed with compact fixed-width directories. -/
theorem gaussianConvolutionDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => gaussianConvolution (q x)) := by
  let n := DirectoryNat.twoPow hq
  let count := (DirectoryNat.constant 2).mul (n.mul n)
  let A := carryAdderDirectory hq
  apply (gaussianCombineDirectory hq).routeInto (LayerDirectory.source count)
  intro shape layer wire hs _ hw
  let w := n.comp hs
  exact .copy (((hw.div w).mul (A.width.comp hs)).add (hw.mod w))

/-- The padded power leaves load the input or the static identity. -/
theorem LayerDirectory.encodedPower {family : List Bool → LayerSchedule}
    (hs : LayerDirectory family) {bits count power : List Bool → ℕ}
    (hb : DirectoryNat bits) (hc : UnaryFn count) (hp : DirectoryNat power)
    (hresult : ∀ x, (family x).resultCount = bits x) {identity : List Bool → ℕ → Bool}
    (hi : ∀ {shape : List Bool → List Bool} {wire : List Bool → ℕ},
      shape ∈ FP → DirectoryNat wire → FPPred (fun x => identity (shape x) (wire x) = true)) :
    LayerDirectory (fun x => encodedPowerSchedule (bits x) (count x) (power x) (family x)
      (hresult x) (identity x)) := by
  apply (LayerDirectory.source hb).routeInto (hs.encodedProductBank hb hc hresult)
  intro shape layer wire hf _ hw
  let W := hs.width.comp hf
  let w := hw.mod W
  exact .branch (w.lt (hb.comp hf))
    (.branch ((hw.div W).lt (hp.comp hf)) (.copy w) (.literal (hi hf w))) (DirectoryGate.constant
      false)

/-- A power selected by its compact block index has the same schedule dimensions. -/
theorem gaussianPolynomialPowerDirectory {q count power : List Bool → ℕ}
    (hq : UnaryFn q) (hc : UnaryFn count) (hp : DirectoryNat power) :
    LayerDirectory (fun x => gaussianPolynomialPower (q x) (count x) (power x)) := by
  let n := DirectoryNat.twoPow hq
  exact (gaussianConvolutionDirectory hq).encodedPower
    ((DirectoryNat.constant 2).mul (n.mul n)) hc hp (fun x => rfl)
    (fun _ wire => (wire.eq (DirectoryNat.constant 0)).of_iff (fun _ => by simp))

end RelativizedClasses
