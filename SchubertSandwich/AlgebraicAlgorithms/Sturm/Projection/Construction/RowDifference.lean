import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.AugmentedArithmetic
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.DensePolynomialLinearOps

/-! # Subtract numerator rows while keeping the clearing denominator -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial PolynomialSystems.Berkowitz

private abbrev Prefix (q : ℕ) := 2 ^ q * 2 ^ q

/-- Send matching coefficients to separate dense subtractors. -/
def sturmRowDifferenceRoute (q wire : ℕ) (a b : SturmRowPrefixLayout) : AddressedGate :=
  let op := densePolynomialLinearOp q true
  let k := wire / op.width
  let bit := wire % op.width
  if bit < Prefix q then .copy (a.numerator + k * a.stride + bit)
  else if bit < 2 * Prefix q then .copy (b.numerator + k * b.stride + (bit - Prefix q))
  else .constant false

/-- Subtract the two packed numerator prefixes coefficientwise in parallel and retain the source. -/
abbrev sturmRowDifferenceBank (S : LayerSchedule) (q count : ℕ) (a b : SturmRowPrefixLayout) :
    LayerSchedule :=
  let A := (densePolynomialLinearOp q true).replicate count
  S.routeInto (A.carryAlong S.width) (A.carryRoute (fun i => sturmRowDifferenceRoute q i a b) .copy)

/-- Pack the numerator together with the left denominator. -/
def sturmRowDifferenceGather (q count hold : ℕ) (a : SturmRowPrefixLayout) (wire : ℕ)
    : AddressedGate :=
  let k := wire / Prefix q
  let bit := wire % Prefix q
  if k < count then .copy (k * (densePolynomialLinearOp q true).width + bit)
  else .copy (hold + (a.denominator + bit))

/-- Pack the numerator difference with the left denominator and copy the original source
registers. -/
def sturmRowDifferenceStage (S : LayerSchedule) (q count : ℕ) (a b : SturmRowPrefixLayout) :
    LayerSchedule :=
  let A := sturmRowDifferenceBank S q count a b
  let hold := count * (densePolynomialLinearOp q true).width
  sturmPackedOutput A (sturmPackedRowWidth q count) hold S.width (sturmRowDifferenceGather
    q count hold a)

/-- The packed row-difference stage has a polynomial-time directory on the two row layouts. -/
theorem sturmRowDifferenceStage_directory {S : List Bool → LayerSchedule} {q count : List Bool → ℕ}
    {a b : List Bool → SturmRowPrefixLayout} (hS : LayerDirectory S) (hq : UnaryFn q)
    (hc : DirectoryNat count) (ha : SturmRowPrefixLayout.Directory a)
      (hb : SturmRowPrefixLayout.Directory b) :
    LayerDirectory (fun x => sturmRowDifferenceStage (S x) (q x) (count x) (a x) (b x)) := by
  let N := DirectoryNat.twoPow hq
  let W := N.mul N
  let hOp := densePolynomialLinearOpDirectory hq true
  let hold := hc.mul hOp.width
  have hBank : LayerDirectory (fun x => sturmRowDifferenceBank (S x) (q x) (count x) (a x)
    (b x)) := by
    apply hS.routeCarryAlong (hOp.replicate hc) hS.width
    · intro shape layer wire hp _ hw
      let w := W.comp hp
      let op := hOp.width.comp hp
      let k := hw.div op
      let bit := hw.mod op
      let left := ((ha.numerator.comp hp).add (k.mul (ha.stride.comp hp))).add bit
      let right := ((hb.numerator.comp hp).add (k.mul (hb.stride.comp hp))).add (bit.sub w)
      exact .branch (bit.lt w) (.copy left)
        (.branch (bit.lt ((DirectoryNat.constant 2).mul w)) (.copy right) (.constant false))
    · intro shape layer wire _ _ hi
      exact .copy hi
  have hGather : DirectoryRouter (fun x _ wire => sturmRowDifferenceGather (q x) (count x)
      (count x * (densePolynomialLinearOp (q x) true).width) (a x) wire) := by
    intro shape layer wire hp _ hw
    let w := W.comp hp
    let k := hw.div w
    let bit := hw.mod w
    exact .branch (k.lt (hc.comp hp)) (.copy ((k.mul (hOp.width.comp hp)).add bit))
      (.copy ((hold.comp hp).add ((ha.denominator.comp hp).add bit)))
  exact sturmPackedOutputDirectory hBank ((hc.add (.constant 1)).mul W) hold hS.width hGather

/-- The row-difference stage preserves the source frame after its result row. -/
theorem sturmRowDifferenceStage_retained {S : LayerSchedule} {q count : ℕ}
    {a b : SturmRowPrefixLayout} (input : Fin S.literalCount → Bool) (k : ℕ) :
    let F := sturmRowDifferenceStage S q count a b
    F.contents input F.depth (sturmPackedRowWidth q count + k) = S.contents input S.depth k := by
  intro F
  let B := sturmRowDifferenceBank S q count a b
  let C := (densePolynomialLinearOp q true).replicate count
  let route (i : ℕ) := sturmRowDifferenceRoute q i a b
  let gather := sturmRowDifferenceGather q count C.width a
  have h := sturmPackedOutput_keep B (sturmPackedRowWidth q count) C.width S.width gather input k
  change F.contents input F.depth (sturmPackedRowWidth q count + k) =
    if k < S.width then B.contents input B.depth (C.width + k) else false at h
  rw [h]
  by_cases hk : k < S.width
  · rw [ite_eq_left hk]
    exact sturmCarryAll_retained S C route input k
  · rw [ite_eq_right hk]
    exact (contents_zero_outside S input S.depth k hk).symm

end RelativizedClasses
