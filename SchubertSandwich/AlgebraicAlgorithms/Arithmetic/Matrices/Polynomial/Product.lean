import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.FactorRouting

/-! # Polynomial matrix products with compact row and column addresses -/

namespace RelativizedClasses

open Complexity

/-- Each matrix is stored row-major in a padded square. -/
abbrev polynomialMatrixProductSource (q : ℕ) : LayerSchedule :=
  bitSource (2 * ((2 ^ q * 2 ^ q) * (2 ^ q * 2 ^ q)))

/-- A product term copies the common-index entry from each matrix. -/
def polynomialMatrixProductFactor (q rows middle columns out term factor bit : ℕ) : AddressedGate :=
  let N := 2 ^ q
  let W := N * N
  let valid := out < rows * columns ∧ term < middle
  if factor = 0 then
    if valid then .copy ((out / columns * N + term) * W + bit) else .constant false
  else if factor = 1 then
    if valid then .copy ((W + (term * N + out % columns)) * W + bit) else .constant false
  else .constant (decide (bit = 0))

/-- The row-major prefix computes a rectangular product in parallel. -/
abbrev polynomialMatrixProductSchedule (q rows middle columns : ℕ) : LayerSchedule :=
  polynomialProductSums (polynomialMatrixProductSource q) q
    (polynomialProductFactorRoute q (polynomialMatrixProductFactor q rows middle columns))

private theorem polynomialMatrixProductFactor_directory
    {q rows middle columns out term factor bit : List Bool → ℕ} (hq : UnaryFn q)
    (hr : DirectoryNat rows) (hm : DirectoryNat middle) (hc : DirectoryNat columns)
    (ho : DirectoryNat out) (ht : DirectoryNat term) (hf : DirectoryNat factor)
      (hb : DirectoryNat bit) :
    DirectoryGate (fun x => polynomialMatrixProductFactor (q x) (rows x) (middle x) (columns x)
      (out x) (term x) (factor x) (bit x)) := by
  let N := DirectoryNat.twoPow hq
  let W := N.mul N
  let active := (ho.lt (hr.mul hc)).and (ht.lt hm)
  let a := ((((ho.div hc).mul N).add ht).mul W).add hb
  let b := ((W.add ((ht.mul N).add (ho.mod hc))).mul W).add hb
  let zero := DirectoryGate.constant false
  exact .branch (hf.eq (.constant 0)) (.branch active (.copy a) zero)
    (.branch (hf.eq (.constant 1)) (.branch active (.copy b) zero) (.test (hb.eq (.constant 0))))

/-- The compact product directory uses only the dimensions and gate indices. -/
theorem polynomialMatrixProductDirectory {q rows middle columns : List Bool → ℕ}
    (hq : UnaryFn q) (hr : DirectoryNat rows) (hm : DirectoryNat middle) (hc : DirectoryNat
      columns) :
    LayerDirectory (fun x =>
      polynomialMatrixProductSchedule (q x) (rows x) (middle x) (columns x)) := by
  let N := DirectoryNat.twoPow hq
  let W := N.mul N
  let source := LayerDirectory.source ((DirectoryNat.constant 2).mul (W.mul W))
  apply polynomialProductSumsDirectory source hq
  apply polynomialProductFactorDirectory hq
  intro shape row term factor bit hshape hrow hterm hfactor hbit
  exact polynomialMatrixProductFactor_directory (hq.comp hshape) (hr.comp hshape)
    (hm.comp hshape) (hc.comp hshape) hrow hterm hfactor hbit

end RelativizedClasses
