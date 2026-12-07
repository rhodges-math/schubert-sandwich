import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.DetSchedule
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.ConvolutionDirectory

/-! # Compact directories for contiguous matrix multiplication and subtraction -/

namespace PolynomialSystems.Berkowitz

open Complexity RelativizedClasses

private abbrev flatInputRoute (q i : ℕ) : AddressedGate :=
  let N := 2 ^ q
  let cell := i / (2 * N)
  let bit := i % (2 * N)
  if bit < N then .copy (cell * N + bit)
  else .copy (matrixBitWidth q + (cell * N + (bit - N)))

private abbrev flatOutputRoute (q i : ℕ) : AddressedGate :=
  .copy ((i / 2 ^ q) * (wordSumSchedule q).width + i % 2 ^ q)

/-- Construct a directory for modular matrix multiplication from the unary word exponent. -/
theorem flatMatrixProductDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => flatMatrixProduct (q x)) := by
  let N := DirectoryNat.twoPow hq
  let W := (N.mul N).mul N
  have hInput : DirectoryRouter (fun x _ i => flatInputRoute (q x) i) := by
    intro shape layer wire hf _ hw
    let N' := N.comp hf
    let W' := W.comp hf
    let t := (DirectoryNat.constant 2).mul N'
    let cell := hw.div t
    let bit := hw.mod t
    exact .branch (bit.lt N') (.copy ((cell.mul N').add bit))
      (.copy (W'.add ((cell.mul N').add (bit.sub N'))))
  have hOutput : DirectoryRouter (fun x _ i => flatOutputRoute (q x) i) := by
    intro shape layer wire hf _ hw
    let N' := N.comp hf
    exact .copy (((hw.div N').mul ((wordSumDirectory hq).width.comp hf)).add (hw.mod N'))
  exact ((LayerDirectory.source ((DirectoryNat.constant 2).mul W)).routeInto
    (matrixProductDirectory hq) hInput).routeInto (LayerDirectory.source W) hOutput

/-- Construct a directory for a balanced matrix product from the unary word and tree exponents. -/
theorem matrixProductBankDirectory {q t : List Bool → ℕ} (hq : UnaryFn q) (ht : UnaryFn t) :
    LayerDirectory (fun x => matrixProductBank (q x) (t x)) :=
  let N := DirectoryNat.twoPow hq
  (flatMatrixProductDirectory hq).encodedProductBank ((N.mul N).mul N) ht (fun _ => rfl)

/-- Construct a directory for modular subtraction from the unary word exponent. -/
theorem wordSubtractDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => wordSubtractSchedule (q x)) := by
  let N := DirectoryNat.twoPow hq
  have hInput : DirectoryRouter (fun x _ wire =>
      if wire < 2 ^ q x then AddressedGate.neg wire else AddressedGate.copy wire) := by
    intro shape layer wire hf _ hw
    exact .branch (hw.lt (N.comp hf)) (.neg hw) (.copy hw)
  have hOutput : DirectoryRouter (fun _ _ wire => AddressedGate.neg wire) := fun _ _ hw => .neg hw
  exact ((LayerDirectory.source ((DirectoryNat.constant 2).mul N)).routeInto
    (carryAdderDirectory hq) hInput).routeInto (LayerDirectory.source N) hOutput

end PolynomialSystems.Berkowitz
