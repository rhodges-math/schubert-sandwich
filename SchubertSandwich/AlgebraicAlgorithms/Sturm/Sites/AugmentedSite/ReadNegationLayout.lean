import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.AugmentedNormalized
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Symbolic.Scaled

/-! # Negate a packed row's numerator while keeping its denominator -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev PWidth (q : ℕ) := 2 ^ q * 2 ^ q

/-- Every subtraction takes a zero prefix followed by the addressed numerator prefix. -/
def sturmSiteNegationGate (q count : ℕ) (layout : SturmRowPrefixLayout) (wire : ℕ)
    : AddressedGate :=
  let T := densePolynomialLinearOp q true
  let slot := wire / T.width
  let bit := wire % T.width
  if PWidth q ≤ bit ∧ bit < T.literalCount then
    layout.coefficientGate 0 count slot (bit - PWidth q)
  else .constant false

/-- Routing one wire into the batched row-negation circuit is a polynomial-time operation. -/
theorem sturmSiteNegationGate_directory {q count wire : List Bool → ℕ} {layout : List Bool →
    SturmRowPrefixLayout}
    (hq : UnaryFn q) (hc : DirectoryNat count) (hi : DirectoryNat wire)
      (hL : SturmRowPrefixLayout.Directory layout) :
    DirectoryGate (fun x => sturmSiteNegationGate (q x) (count x) (layout x) (wire x)) := by
  let T := densePolynomialLinearOpDirectory hq true
  let N := DirectoryNat.twoPow hq
  let W := N.mul N
  let slot := hi.div T.width
  let bit := hi.mod T.width
  exact .branch ((W.le bit).and (bit.lt T.literalCount))
    (SturmRowPrefixLayout.coefficientGate_directory hL (.constant 0) hc slot (bit.sub W))
      (.constant false)

/-- The saved registers supply the unmodified denominator and the next row. -/
abbrev sturmSiteNegationBank (S : LayerSchedule) (q count : ℕ) (layout : SturmRowPrefixLayout) :
    LayerSchedule :=
  let T := (densePolynomialLinearOp q true).replicate count
  S.routeInto (T.carryAlong S.width) (T.carryRoute (sturmSiteNegationGate q count layout)
    AddressedGate.copy)

/-- Read a negated coefficient from its circuit and copy the denominator from the retained row. -/
def sturmSiteNegationPack (q count : ℕ) (layout : SturmRowPrefixLayout) (wire : ℕ)
    : AddressedGate :=
  let W := PWidth q
  let T := densePolynomialLinearOp q true
  let slot := wire / W
  let bit := wire % W
  if slot < count then .copy (slot * T.width + bit)
  else .copy (count * T.width + (layout.denominator + bit))

/-- The negated row comes first, followed by all original source registers. -/
abbrev sturmSiteNegatedRow (S : LayerSchedule) (q count : ℕ) (layout : SturmRowPrefixLayout)
    : LayerSchedule :=
  let T := (densePolynomialLinearOp q true).replicate count
  sturmPackedOutput (sturmSiteNegationBank S q count layout) (sturmPackedRowWidth q count)
    T.width S.width (sturmSiteNegationPack q count layout)

/-- The schedule that negates the row's numerator and retains its denominator has a polynomial-time
directory. -/
theorem sturmSiteNegatedRow_directory {S : List Bool → LayerSchedule} {q count : List Bool → ℕ}
    {layout : List Bool → SturmRowPrefixLayout} (hS : LayerDirectory S) (hq : UnaryFn q)
    (hc : DirectoryNat count) (hL : SturmRowPrefixLayout.Directory layout) :
    LayerDirectory (fun x => sturmSiteNegatedRow (S x) (q x) (count x) (layout x)) := by
  let T := densePolynomialLinearOpDirectory hq true
  let bank := T.replicate hc
  let N := DirectoryNat.twoPow hq
  let W := N.mul N
  let work := hS.routeCarryAlong bank hS.width
    (core := fun x => sturmSiteNegationGate (q x) (count x) (layout x))
    (hold := fun _ => AddressedGate.copy)
    (fun hf _ hi => sturmSiteNegationGate_directory (hq.comp hf) (hc.comp hf) hi (hL.comp hf))
    (fun _ _ hi => .copy hi)
  apply sturmPackedOutputDirectory work ((hc.add (.constant 1)).mul W) bank.width hS.width
  intro shape layer wire hf _ hi
  let w := W.comp hf
  let k := hi.div w
  let b := hi.mod w
  let size := T.width.comp hf
  let count := hc.comp hf
  exact .branch (k.lt count) (.copy ((k.mul size).add b))
    (.copy (((count.mul size)).add ((hL.denominator.comp hf).add b)))

/-- The untouched source registers are available behind the new row. -/
theorem sturmSiteNegatedRow_retained (S : LayerSchedule) (q count : ℕ) (layout
    : SturmRowPrefixLayout)
    (input : Fin S.literalCount → Bool) (wire : ℕ) :
    let C := sturmSiteNegatedRow S q count layout
    C.contents input C.depth (sturmPackedRowWidth q count + wire) =
      S.contents input S.depth wire := by
  intro C
  let T := (densePolynomialLinearOp q true).replicate count
  let A := sturmSiteNegationBank S q count layout
  have h := sturmPackedOutput_keep A (sturmPackedRowWidth q count) T.width S.width
    (sturmSiteNegationPack q count layout) input wire
  change C.contents input C.depth _ =
    (if wire < S.width then A.contents input A.depth (T.width + wire) else false) at h
  rw [h]
  by_cases hw : wire < S.width
  · rw [ite_eq_left hw]
    exact sturmCarryAll_retained S T (sturmSiteNegationGate q count layout) input wire
  · rw [ite_eq_right hw]
    exact (contents_zero_outside S input S.depth wire hw).symm

end RelativizedClasses
