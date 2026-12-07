import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.AugmentedNormalized
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.ProductDirectory

/-! # Packed radix addresses for the derivative of one symbolic Sturm row -/

namespace RelativizedClasses

open Complexity

private abbrev PrefixWidth (q : ℕ) := 2 ^ q * 2 ^ q

/-- Each multiplier reads one radix coefficient and the successor of its row index. -/
def sturmDerivativeInputGate (q count : ℕ) (layout : SturmRowPrefixLayout) (wire : ℕ)
    : AddressedGate :=
  let n := 2 ^ q
  let block := wire / (productSchedule q).width
  let row := block / n
  let digit := block % n
  let bit := wire % (productSchedule q).width
  if bit < n then layout.coefficientGate 0 count (row + 1) (digit * n + bit)
  else if bit < 2 * n then .constant ((row + 1).testBit (bit - n))
  else .constant false

/-- The gate that loads a packed row coefficient into the derivative circuit is computable in
polynomial time. -/
theorem sturmDerivativeInputGate_directory {q count wire : List Bool → ℕ}
    {layout : List Bool → SturmRowPrefixLayout} (hq : UnaryFn q)
    (hc : DirectoryNat count) (hl : SturmRowPrefixLayout.Directory layout) (hi : DirectoryNat
      wire) :
    DirectoryGate (fun x => sturmDerivativeInputGate (q x) (count x) (layout x) (wire x)) := by
  let n := DirectoryNat.twoPow hq
  let width := (productDirectory hq).width
  let block := hi.div width
  let row := (block.div n).add (.constant 1)
  let digit := block.mod n
  let bit := hi.mod width
  exact .branch (bit.lt n) (SturmRowPrefixLayout.coefficientGate_directory hl (.constant 0) hc row
    ((digit.mul n).add bit)) (.branch (bit.lt ((DirectoryNat.constant 2).mul n))
      (.test (row.testBit (bit.sub n))) (.constant false))

/-- Gather derivative digits and the original denominator. -/
def sturmDerivativeOutputGate (q count keepAt : ℕ) (layout : SturmRowPrefixLayout)
    (wire : ℕ) : AddressedGate :=
  let n := 2 ^ q
  if wire / PrefixWidth q < count then .copy (wire / n * (productSchedule q).width + wire % n)
  else .copy (keepAt + (layout.denominator + wire % PrefixWidth q))

/-- The gate packing derivative coefficients and the retained denominator is polynomial-time
addressable. -/
theorem sturmDerivativeOutputGate_directory {q count keepAt wire : List Bool → ℕ}
    {layout : List Bool → SturmRowPrefixLayout} (hq : UnaryFn q)
    (hc : DirectoryNat count) (hk : DirectoryNat keepAt) (hl : SturmRowPrefixLayout.Directory
      layout)
    (hi : DirectoryNat wire) :
    DirectoryGate (fun x => sturmDerivativeOutputGate (q x) (count x) (keepAt x) (layout x)
      (wire x)) := by
  let n := DirectoryNat.twoPow hq
  let stride := n.mul n
  let width := (productDirectory hq).width
  exact .branch ((hi.div stride).lt hc) (.copy (((hi.div n).mul width).add (hi.mod n)))
    (.copy (hk.add (hl.denominator.add (hi.mod stride))))

/-- A derivative uses one independent word product per stored numerator digit. -/
abbrev sturmDerivativeRowBank (q count : ℕ) : LayerSchedule :=
  (productSchedule q).replicate (count * 2 ^ q)

/-- Apply the derivative packet while retaining every original source register. -/
def sturmDerivativeRowStage (source : LayerSchedule) (q count : ℕ) (layout : SturmRowPrefixLayout) :
    LayerSchedule :=
  let bank := sturmDerivativeRowBank q count
  let core := source.routeInto (bank.carryAlong source.width)
    (bank.carryRoute (sturmDerivativeInputGate q count layout) AddressedGate.copy)
  sturmPackedOutput core (sturmPackedRowWidth q count) bank.width source.width
    (sturmDerivativeOutputGate q count bank.width layout)

/-- The packed symbolic derivative stage has a polynomial-time directory. -/
theorem sturmDerivativeRowStage_directory {source : List Bool → LayerSchedule}
    {q count : List Bool → ℕ} {layout : List Bool → SturmRowPrefixLayout}
    (hs : LayerDirectory source) (hq : UnaryFn q) (hc : DirectoryNat count)
    (hl : SturmRowPrefixLayout.Directory layout) :
    LayerDirectory (fun x => sturmDerivativeRowStage (source x) (q x) (count x) (layout x)) := by
  let n := DirectoryNat.twoPow hq
  let bank := (productDirectory hq).replicate (hc.mul n)
  have core := hs.routeCarryAlong bank hs.width
    (core := fun x => sturmDerivativeInputGate (q x) (count x) (layout x))
    (hold := fun _ => AddressedGate.copy)
    (fun hf _ hi => sturmDerivativeInputGate_directory (hq.comp hf) (hc.comp hf) (hl.comp hf) hi)
    (fun _ _ hi => DirectoryGate.copy hi)
  apply sturmPackedOutputDirectory core ((hc.add (.constant 1)).mul (n.mul n)) bank.width hs.width
  intro shape layer wire hf _ hi
  exact sturmDerivativeOutputGate_directory (hq.comp hf) (hc.comp hf) (bank.width.comp hf)
    (hl.comp hf) hi

/-- The derivative stage retains every original source register after its output row. -/
theorem sturmDerivativeRowStage_retained (source : LayerSchedule) (q count : ℕ) (layout
    : SturmRowPrefixLayout)
    (input : Fin source.literalCount → Bool) (k : ℕ) :
    let S := sturmDerivativeRowStage source q count layout
    S.contents input S.depth (sturmPackedRowWidth q count + k) = source.contents input
      source.depth k := by
  intro S
  let bank := sturmDerivativeRowBank q count
  let load := sturmDerivativeInputGate q count layout
  let A := source.routeInto (bank.carryAlong source.width) (bank.carryRoute load AddressedGate.copy)
  calc
    _ = (if k < source.width then A.contents input A.depth (bank.width + k) else false) :=
      sturmPackedOutput_keep A (sturmPackedRowWidth q count) bank.width source.width
        (sturmDerivativeOutputGate q count bank.width layout) input k
    _ = _ := by
      by_cases hk : k < source.width
      · rw [ite_eq_left hk]
        exact sturmCarryAll_retained source bank load input k
      · rw [ite_eq_right hk]
        exact (contents_zero_outside source input _ k hk).symm

end RelativizedClasses
