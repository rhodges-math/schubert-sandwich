import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.AugmentedLayout
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Symbolic.Scaled

/-! # Feed the cleared remainder calculation from addressed symbolic rows -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ
private abbrev PWidth (q : ℕ) := 2 ^ q * 2 ^ q

/-- Load the two numerator banks followed by the left denominator prefix. -/
def sturmSiteScaledRoute (q count : ℕ) (a b : SturmRowPrefixLayout) (wire : ℕ) : AddressedGate :=
  let splitAt := 2 * count * PWidth q
  if wire < splitAt then sturmRowPairGate q count a b wire
  else .copy (a.denominator + (wire - splitAt))

/-- The route that loads the two scaled-remainder rows is computable in polynomial time. -/
theorem sturmSiteScaledRoute_directory {q count wire : List Bool → ℕ} {a b : List Bool →
    SturmRowPrefixLayout}
    (hq : UnaryFn q) (hc : DirectoryNat count) (hi : DirectoryNat wire)
    (ha : SturmRowPrefixLayout.Directory a) (hb : SturmRowPrefixLayout.Directory b) :
    DirectoryGate (fun x => sturmSiteScaledRoute (q x) (count x) (a x) (b x) (wire x)) := by
  let N := DirectoryNat.twoPow hq
  let splitAt := ((DirectoryNat.constant 2).mul hc).mul (N.mul N)
  exact .branch (hi.lt splitAt) (sturmRowPairGate_directory hq hc ha hb hi)
    (.copy (ha.denominator.add (hi.sub splitAt)))

/-- Route the prefixed rows into the existing polynomial remainder circuit. -/
abbrev sturmSiteScaledRemainder (S : LayerSchedule) (q count ec width m n power : ℕ)
    (a b : SturmRowPrefixLayout) : LayerSchedule :=
  S.routeInto (sturmScaledArithmetic q ⟨true, m, n, 0⟩ count ec width power)
    (sturmSiteScaledRoute q count a b)

/-- The scaled remainder test has a polynomial-time directory on compact degree, exponent and
row-layout data. -/
theorem sturmSiteScaledRemainder_directory {S : List Bool → LayerSchedule}
    {q count ec width m n power : List Bool → ℕ} {a b : List Bool → SturmRowPrefixLayout}
    (hS : LayerDirectory S) (hq : UnaryFn q) (hc : DirectoryNat count) (he : DirectoryNat ec)
    (hw : DirectoryNat width) (hm : DirectoryNat m) (hn : DirectoryNat n) (hp : DirectoryNat power)
    (ha : SturmRowPrefixLayout.Directory a) (hb : SturmRowPrefixLayout.Directory b) :
    LayerDirectory (fun x => sturmSiteScaledRemainder (S x) (q x) (count x) (ec x) (width x)
      (m x) (n x) (power x) (a x) (b x)) := by
  apply hS.routeInto (sturmScaledArithmeticDirectory hq (t := fun x => ⟨true, m x, n x, 0⟩)
    (FPPred.const (true = true)) hm hn (.constant 0) hc he hw hp)
  intro shape layer wire hf _ hi
  exact sturmSiteScaledRoute_directory (hq.comp hf) (hc.comp hf) hi (ha.comp hf) (hb.comp hf)

private theorem sturmSiteScaledRoute_pack {q vars base count ec width power : ℕ}
    {t : SturmMatrixTag}
    {p r : SymbolicSturmRow (Coeff vars)} {a b : SturmRowPrefixLayout} (read : ℕ → Bool)
    (ha : a.Reads q base count read p) (hb : b.Reads q base count read r)
    (hp : p.numerator.natDegree < count) (hr : r.numerator.natDegree < count) :
    (fun wire : Fin (sturmScaledArithmetic q t count ec width power).literalCount =>
      (sturmSiteScaledRoute q count a b wire.val).eval read) =
      sturmScaledInputs base count t ec width p.numerator r.numerator p.denominator := by
  funext wire
  let splitAt := 2 * count * PWidth q
  have hWire : wire.val < (2 * count + 1) * PWidth q := wire.isLt
  change (if wire.val < splitAt then sturmRowPairGate q count a b wire.val
    else AddressedGate.copy (a.denominator + (wire.val - splitAt))).eval read =
    (if wire.val < splitAt then sturmCoefficientBits (q := q) base count p.numerator
      r.numerator wire.val
      else if h : wire.val - splitAt < PWidth q then
        polynomialPrefixBits (radixWordPolynomial base p.denominator) ⟨wire.val - splitAt, h⟩
      else false)
  by_cases h : wire.val < splitAt
  · rw [ite_eq_left h, ite_eq_left h]
    exact sturmRowPairGate_eval ha hb hp hr ⟨wire.val, h⟩
  · have hDen : wire.val - splitAt < PWidth q := by
      rw [Nat.add_mul, Nat.one_mul] at hWire
      change wire.val < splitAt + PWidth q at hWire
      omega
    rw [ite_eq_right h, ite_eq_right h, dite_eq_left hDen, AddressedGate.eval]
    exact ha.2 ⟨wire.val - splitAt, hDen⟩

/-- Every bit of the selected coefficient agrees with the exact cleared symbolic remainder. -/
theorem sturmSiteScaledRemainder_prefix {S : LayerSchedule} {q vars base count sampleBits m
    n power : ℕ}
    {a b : SturmRowPrefixLayout} {p r : SymbolicSturmRow (Coeff vars)}
    (input : Fin S.literalCount → Bool)
    (ha : a.Reads q base count (S.contents input S.depth) p)
    (hb : b.Reads q base count (S.contents input S.depth) r)
    (h : SturmPrefixArithmeticBounds q base count sampleBits ⟨true, m, n, 0⟩ p r)
    (hThree : 3 ≤ 2 ^ q) (hDegrees : n ≤ m) (hPower : power < 2 ^ q - 1)
    (bit : Fin (PWidth q)) :
    let ec := base ^ vars
    let width := integerGridDeterminantWidth ec sampleBits
    let C := sturmSiteScaledRemainder S q count ec width m n power a b
    C.contents input C.depth bit.val =
      polynomialPrefixBits (radixWordPolynomial base ((p.remainder r m n).coefficientSign
        power)) bit := by
  intro ec width C
  let t : SturmMatrixTag := ⟨true, m, n, 0⟩
  let T := sturmScaledArithmetic q t count ec width power
  change (S.routeInto T (sturmSiteScaledRoute q count a b)).contents input _ bit.val = _
  rw [LayerSchedule.routeInto_contents,
    sturmSiteScaledRoute_pack (t := t) (power := power) _ ha hb h.left_degree h.right_degree]
  exact sturmScaledArithmetic_prefix base count m n power h.order hThree hDegrees h.radix
    h.exponents
    hPower p r h.left_degree h.right_degree h.grid h.division bit

end RelativizedClasses
