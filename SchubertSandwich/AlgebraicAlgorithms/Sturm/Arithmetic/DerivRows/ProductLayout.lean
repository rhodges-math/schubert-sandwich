import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.DerivRows.Layout
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.FactorRouting

/-! # Packed radix routing for products of symbolic Sturm rows -/

namespace RelativizedClasses

open Complexity

private abbrev PrefixWidth (q : ℕ) := 2 ^ q * 2 ^ q

/-- Select two numerator factors, two denominator factors, or a padded product. -/
def sturmMultiplyRowFactorGate (count : ℕ) (left right : SturmRowPrefixLayout)
    (o term factor bit : ℕ) : AddressedGate :=
  if factor = 0 then
    if o < count then
      if term ≤ o then left.coefficientGate 0 count term bit else .constant false
    else if o = count ∧ term = 0 then .copy (left.denominator + bit) else .constant false
  else if factor = 1 then
    if o < count then right.coefficientGate 0 count (o - term) bit
    else .copy (right.denominator + bit)
  else .constant (bit = 0)

/-- The gate reading a numerator or denominator factor for symbolic row multiplication is computable
in polynomial time. -/
theorem sturmMultiplyRowFactorGate_directory {count o term factor bit : List Bool → ℕ}
    {left right : List Bool → SturmRowPrefixLayout}
    (hc : DirectoryNat count) (hl : SturmRowPrefixLayout.Directory left)
      (hr : SturmRowPrefixLayout.Directory right)
    (ho : DirectoryNat o) (ht : DirectoryNat term) (hf : DirectoryNat factor)
      (hb : DirectoryNat bit) :
    DirectoryGate (fun x => sturmMultiplyRowFactorGate (count x) (left x) (right x)
      (o x) (term x) (factor x) (bit x)) := by
  let z := DirectoryNat.constant 0
  let one := DirectoryNat.constant 1
  let leftCoeff := SturmRowPrefixLayout.coefficientGate_directory hl z hc ht hb
  let rightCoeff := SturmRowPrefixLayout.coefficientGate_directory hr z hc (ho.sub ht) hb
  exact .branch (hf.eq z)
    (.branch (ho.lt hc) (.branch (ht.le ho) leftCoeff (.constant false))
      (.branch ((ho.eq hc).and (ht.eq z)) (.copy (hl.denominator.add hb)) (.constant false)))
    (.branch (hf.eq one) (.branch (ho.lt hc) rightCoeff (.copy (hr.denominator.add hb)))
      (.test (hb.eq z)))

/-- Project the low radix prefix of each polynomial sum into its row slot. -/
def sturmMultiplyRowGather (q wire : ℕ) : AddressedGate :=
  .copy (wire / PrefixWidth q * (densePolynomialSumBank q q).width + wire % PrefixWidth q)

/-- The gate packing the coefficient and denominator products is polynomial-time addressable. -/
theorem sturmMultiplyRowGather_directory {q wire : List Bool → ℕ} (hq : UnaryFn q)
    (hw : DirectoryNat wire) :
    DirectoryGate (fun x => sturmMultiplyRowGather (q x) (wire x)) := by
  let n := DirectoryNat.twoPow hq
  let stride := n.mul n
  exact .copy (((hw.div stride).mul (densePolynomialSumBankDirectory hq hq).width).add
    (hw.mod stride))

/-- Read the source registers into the parallel sum-of-products circuit. -/
abbrev sturmMultiplyRowBank (sourceWidth q count : ℕ) (left right : SturmRowPrefixLayout)
    : LayerSchedule :=
  polynomialProductSums (bitSource sourceWidth) q
    (polynomialProductFactorRoute q (sturmMultiplyRowFactorGate count left right))

/-- Multiply two rows and retain all original source registers. -/
def sturmMultiplyRowStage (source : LayerSchedule) (q count : ℕ) (left right
    : SturmRowPrefixLayout) :
    LayerSchedule :=
  let bank := sturmMultiplyRowBank source.width q count left right
  let core := source.routeInto (bank.carryAlong source.width)
    (bank.carryRoute AddressedGate.copy AddressedGate.copy)
  sturmPackedOutput core (sturmPackedRowWidth q count) bank.width source.width
    (sturmMultiplyRowGather q)

/-- Multiplying two packed symbolic rows has a polynomial-time schedule directory. -/
theorem sturmMultiplyRowStage_directory {source : List Bool → LayerSchedule} {q count
    : List Bool → ℕ}
    {left right : List Bool → SturmRowPrefixLayout} (hs : LayerDirectory source) (hq : UnaryFn q)
    (hc : DirectoryNat count) (hl : SturmRowPrefixLayout.Directory left)
      (hr : SturmRowPrefixLayout.Directory right) :
    LayerDirectory (fun x => sturmMultiplyRowStage (source x) (q x) (count x) (left x)
      (right x)) := by
  let n := DirectoryNat.twoPow hq
  have bank : LayerDirectory (fun x => sturmMultiplyRowBank (source x).width (q x) (count x)
    (left x) (right x)) := by
    apply polynomialProductSumsDirectory (LayerDirectory.source hs.width) hq
    apply polynomialProductFactorDirectory hq
    intro shape o term factor bit hf ho ht hj hb
    exact sturmMultiplyRowFactorGate_directory (hc.comp hf) (hl.comp hf) (hr.comp hf) ho ht hj hb
  have core := hs.routeCarryAlong bank hs.width (core := fun _ => AddressedGate.copy)
    (hold := fun _ => AddressedGate.copy)
    (fun _ _ hi => DirectoryGate.copy hi) (fun _ _ hi => DirectoryGate.copy hi)
  apply sturmPackedOutputDirectory core ((hc.add (.constant 1)).mul (n.mul n)) bank.width hs.width
  intro shape layer wire hf _ hi
  exact sturmMultiplyRowGather_directory (hq.comp hf) hi

/-- The row product is followed by an unchanged copy of the source frame. -/
theorem sturmMultiplyRowStage_retained (source : LayerSchedule) (q count : ℕ)
    (left right : SturmRowPrefixLayout) (input : Fin source.literalCount → Bool) (k : ℕ) :
    let S := sturmMultiplyRowStage source q count left right
    S.contents input S.depth (sturmPackedRowWidth q count + k) = source.contents input
      source.depth k := by
  intro S
  let bank := sturmMultiplyRowBank source.width q count left right
  let A := source.routeInto (bank.carryAlong source.width)
    (bank.carryRoute AddressedGate.copy AddressedGate.copy)
  calc
    _ = (if k < source.width then A.contents input A.depth (bank.width + k) else false) :=
      sturmPackedOutput_keep A (sturmPackedRowWidth q count) bank.width source.width
        (sturmMultiplyRowGather q) input k
    _ = _ := by
      by_cases hk : k < source.width
      · rw [ite_eq_left hk]
        exact sturmCarryAll_retained source bank AddressedGate.copy input k
      · rw [ite_eq_right hk]
        exact (contents_zero_outside source input _ k hk).symm

end RelativizedClasses
