import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.ConvolutionDirectory
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.TaylorPowerFrame

/-! # A dense Gaussian numerator and a separate common denominator word -/

namespace RelativizedClasses

open Complexity Polynomial
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Join the dense numerator bits to the common denominator's modular word. -/
noncomputable def polynomialWithDenominatorBits {q : ℕ} (p : GaussianModPolynomial q) (d : Word q)
    (slot : Fin (gaussianCoefficientCapacity q + 2 ^ q)) : Bool :=
  if h : slot.val < gaussianCoefficientCapacity q then gaussianPolynomialBits p ⟨slot.val, h⟩
  else modularBit d ⟨slot.val - gaussianCoefficientCapacity q, by omega⟩

/-- Read a bit in the numerator prefix. -/
theorem polynomialWithDenominatorBits_numerator {q : ℕ} (p : GaussianModPolynomial q) (d : Word q)
    (bit : Fin (gaussianCoefficientCapacity q)) :
    polynomialWithDenominatorBits p d (bit.castLE (Nat.le_add_right _ _)) = gaussianPolynomialBits
      p bit := by
  unfold polynomialWithDenominatorBits
  simp only [Fin.val_castLE, dite_eq_left bit.isLt]

/-- Read a bit in the denominator suffix. -/
theorem polynomialDenominatorBits_read {q : ℕ} (p : GaussianModPolynomial q) (d : Word q)
    (bit : Fin (2 ^ q)) :
    polynomialWithDenominatorBits p d ⟨gaussianCoefficientCapacity q + bit.val,
      Nat.add_lt_add_left bit.isLt _⟩ = modularBit d bit := by
  unfold polynomialWithDenominatorBits
  rw [dite_eq_right (show ¬ gaussianCoefficientCapacity q + bit.val < gaussianCoefficientCapacity
    q by omega)]
  exact congrArg (modularBit d) (Fin.ext (Nat.add_sub_cancel_left _ _))

/-- The two input records each store the numerator followed by one denominator word. -/
abbrev polynomialProductSource (q : ℕ) : LayerSchedule :=
  bitSource (2 * (gaussianCoefficientCapacity q + 2 ^ q))

/-- The convolution reads the two dense numerator prefixes. -/
def polynomialProductNumeratorRoute (q wire : ℕ) : AddressedGate :=
  .copy (if wire < gaussianCoefficientCapacity q then wire else wire + 2 ^ q)

/-- Keep both denominator words beside the convolution registers. -/
def polynomialProductDenominatorRoute (q wire : ℕ) : AddressedGate :=
  let G := gaussianCoefficientCapacity q
  .copy (if wire < 2 ^ q then G + wire else 2 * G + wire)

/-- Multiply the numerator polynomials while retaining the two denominator words. -/
abbrev polynomialProductNumeratorFrame (q : ℕ) : LayerSchedule :=
  let G := gaussianConvolution q
  (polynomialProductSource q).routeInto (G.carryAlong (2 * 2 ^ q))
    (G.carryRoute (polynomialProductNumeratorRoute q) (polynomialProductDenominatorRoute q))

/-- After the numerator, multiply the denominators and carry the finished numerator. -/
abbrev polynomialProductDenominatorFrame (q : ℕ) : LayerSchedule :=
  let S := productSchedule q
  (polynomialProductNumeratorFrame q).routeInto (S.carryAlong (gaussianCoefficientCapacity q))
    (S.carryRoute (fun wire => .copy ((gaussianConvolution q).width + wire)) AddressedGate.copy)

/-- Return the numerator followed by the product denominator. -/
def polynomialProductOutputRoute (q wire : ℕ) : AddressedGate :=
  if wire < gaussianCoefficientCapacity q then .copy ((productSchedule q).width + wire)
  else .copy (wire - gaussianCoefficientCapacity q)

/-- Multiply two Gaussian polynomials represented with an unreduced common denominator. -/
abbrev polynomialWithDenominatorProduct (q : ℕ) : LayerSchedule :=
  (polynomialProductDenominatorFrame q).routeInto (bitSource (gaussianCoefficientCapacity q
    + 2 ^ q))
    (polynomialProductOutputRoute q)

/-- The addressed denominator and numerator phases are independent of coefficient values. -/
theorem polynomialDenominatorProductDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => polynomialWithDenominatorProduct (q x)) := by
  let n := DirectoryNat.twoPow hq
  let G := (DirectoryNat.constant 2).mul (n.mul n)
  let both := (DirectoryNat.constant 2).mul n
  let C := gaussianConvolutionDirectory hq
  let P := productDirectory hq
  have num : LayerDirectory (fun x => polynomialProductNumeratorFrame (q x)) := by
    apply (LayerDirectory.source ((DirectoryNat.constant 2).mul (G.add n))).routeCarryAlong C both
    · intro shape layer wire hs _ hw
      let p := G.comp hs
      exact .copy (DirectoryNat.branch (hw.lt p) hw (hw.add (n.comp hs)))
    · intro shape layer wire hs _ hw
      let p := G.comp hs
      exact .copy (DirectoryNat.branch (hw.lt (n.comp hs)) (p.add hw)
        (((DirectoryNat.constant 2).mul p).add hw))
  have den : LayerDirectory (fun x => polynomialProductDenominatorFrame (q x)) := by
    apply num.routeCarryAlong P G
    · intro shape layer wire hs _ hw
      exact .copy ((C.width.comp hs).add hw)
    · intro shape layer wire hs _ hw
      exact .copy hw
  apply den.routeInto (LayerDirectory.source (G.add n))
  intro shape layer wire hs _ hw
  let p := G.comp hs
  exact .branch (hw.lt p) (.copy ((P.width.comp hs).add hw)) (.copy (hw.sub p))

end RelativizedClasses
