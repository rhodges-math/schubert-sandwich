import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.ProductDirectory
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.ConvolutionSeparated

/-! # Compact directories for matrix products and Toeplitz convolution -/

namespace RelativizedClasses

open Complexity

private theorem matrixArmRouter {q : List Bool → ℕ} (hq : UnaryFn q) :
    DirectoryRouter (fun x _ wire => matrixProductArmRoute (q x) wire) := by
  intro shape layer wire hshape _ hw
  let n := (DirectoryNat.twoPow hq).comp hshape
  let width := (productDirectory hq).width.comp hshape
  let arm := hw.div width
  let i := hw.mod width
  let cell := arm.div n
  let k := arm.mod n
  let W := (DirectoryNat.constant 2).mul n
  let first := ((((cell.div n).mul n).add k).mul W).add i
  let second := (((k.mul n).add (cell.mod n)).mul W).add i
  exact .branch (i.lt n) (.copy first) (.branch (i.lt W) (.copy second) (DirectoryGate.constant
    false))

private theorem matrixSumRouter {q : List Bool → ℕ} (hq : UnaryFn q) :
    DirectoryRouter (fun x _ wire => matrixProductSumRoute (q x) wire) := by
  intro shape layer wire hshape _ hw
  let n := (DirectoryNat.twoPow hq).comp hshape
  let Ws := (wordSumDirectory hq).width.comp hshape
  let Wa := (carryAdderDirectory hq).width.comp hshape
  let Wp := (productDirectory hq).width.comp hshape
  let cell := hw.div Ws
  let k := hw.mod Ws
  let j := k.div Wa
  let i := k.mod Wa
  let address := ((((cell.mul n).add j).mul Wp).add i)
  exact .branch (i.lt n) (.copy address) (DirectoryGate.constant false)

/-- The matrix product directory addresses exact modular product and sum blocks. -/
theorem matrixProductDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => matrixProductSchedule (q x)) := by
  let n := DirectoryNat.twoPow hq
  let W := (n.mul n).mul ((DirectoryNat.constant 2).mul n)
  let products := (productDirectory hq).replicate ((n.mul n).mul n)
  let sums := (wordSumDirectory hq).replicate (n.mul n)
  exact ((LayerDirectory.source W).routeInto products (matrixArmRouter hq)).routeInto sums
    (matrixSumRouter hq)

private theorem convolutionMatrixRouter {q : List Bool → ℕ} (hq : UnaryFn q) :
    DirectoryRouter (fun x _ wire => convolutionMatrixRoute (q x) wire) := by
  intro shape layer wire hf _ hw
  let n := (DirectoryNat.twoPow hq).comp hf
  let W := (DirectoryNat.constant 2).mul n
  let cell := hw.div W
  let a := cell.div n
  let b := cell.mod n
  let k := hw.mod W
  exact .branch (k.lt n)
    (.branch (b.le a) (.copy (((a.sub b).mul W).add k)) (DirectoryGate.constant false))
    (.branch (b.eq (DirectoryNat.constant 0)) (.copy ((a.mul W).add k)) (DirectoryGate.constant
      false))

private theorem convolutionResultRouter {q : List Bool → ℕ} (hq : UnaryFn q) :
    DirectoryRouter (fun x _ wire => convolutionResultRoute (q x) wire) := by
  intro shape layer wire hf _ hw
  let n := (DirectoryNat.twoPow hq).comp hf
  let W := (wordSumDirectory hq).width.comp hf
  exact .copy ((((hw.div n).mul n).mul W).add (hw.mod n))

/-- The Toeplitz construction has a compact directory even when its address
space is too large to expand the full circuit. -/
theorem convolutionDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => convolutionSchedule (q x)) := by
  let n := DirectoryNat.twoPow hq
  let s := LayerDirectory.source (n.mul ((DirectoryNat.constant 2).mul n))
  let t := LayerDirectory.source (n.mul n)
  exact (s.routeInto (matrixProductDirectory hq) (convolutionMatrixRouter hq)).routeInto t
    (convolutionResultRouter hq)

private theorem convolutionSeparatedRouter {q : List Bool → ℕ} (hq : UnaryFn q) :
    DirectoryRouter (fun x _ wire => convolutionSeparatedRoute (q x) wire) := by
  intro shape layer wire hf _ hw
  let n := (DirectoryNat.twoPow hq).comp hf
  let W := (DirectoryNat.constant 2).mul n
  let i := hw.div W
  let j := hw.mod W
  let k := DirectoryNat.branch (j.lt n) ((i.mul n).add j)
    ((n.mul n).add ((i.mul n).add (j.sub n)))
  exact .copy k

/-- Two contiguous input prefixes only add one compactly described route. -/
theorem convolutionSeparatedDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => convolutionSeparated (q x)) := by
  let n := DirectoryNat.twoPow hq
  exact (LayerDirectory.source ((DirectoryNat.constant 2).mul (n.mul n))).routeInto
    (convolutionDirectory hq) (convolutionSeparatedRouter hq)

end RelativizedClasses
