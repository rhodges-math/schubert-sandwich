import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.AugmentedLayout
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Symbolic.Scaled

/-! # Multiply a packed numerator coefficient by its shared denominator -/

namespace RelativizedClasses

open Complexity PolynomialSystems

private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ
private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The leading test reads just one numerator prefix and the shared denominator. -/
abbrev sturmSiteCoefficientSign (S : LayerSchedule) (q index : ℕ) (layout : SturmRowPrefixLayout) :
    LayerSchedule :=
  S.routeInto (convolutionSeparated q) (sturmPrefixPairGate (2 ^ q * 2 ^ q)
    (layout.numerator + index * layout.stride) layout.denominator)

/-- The schedule that reads the sign of an addressed row coefficient has a polynomial-time
directory. -/
theorem sturmSiteCoefficientSign_directory {S : List Bool → LayerSchedule}
    {q index : List Bool → ℕ} {layout : List Bool → SturmRowPrefixLayout}
    (hS : LayerDirectory S) (hq : UnaryFn q) (hi : DirectoryNat index)
    (hL : SturmRowPrefixLayout.Directory layout) :
    LayerDirectory (fun x => sturmSiteCoefficientSign (S x) (q x) (index x) (layout x)) := by
  let N := DirectoryNat.twoPow hq
  let offset := hL.numerator.add (hi.mul hL.stride)
  apply hS.routeInto (convolutionSeparatedDirectory hq)
  intro shape layer wire hf _ hw
  exact sturmPrefixPairGate_directory ((N.mul N).comp hf) (offset.comp hf) (hL.denominator.comp
    hf) hw

/-- Sites ten and eleven are the exact polynomial signs of their addressed leading terms. -/
theorem sturmSiteCoefficientSign_prefix {S : LayerSchedule} {q vars base count : ℕ}
    {layout : SturmRowPrefixLayout} {p : SymbolicSturmRow (Coeff vars)}
    (input : Fin S.literalCount → Bool) (h : layout.Reads q base count (S.contents input S.depth) p)
    (j : Fin count) (bit : Fin (2 ^ q * 2 ^ q)) :
    let C := sturmSiteCoefficientSign S q j.val layout
    C.contents input C.depth bit.val =
      polynomialPrefixBits (radixWordPolynomial base (p.coefficientSign j.val)) bit := by
  intro C
  let H : Coeff vars →+* Polynomial (Word q) :=
    (Polynomial.mapRingHom (Int.castRingHom (Word q))).comp (radixPolynomial base)
  let numerator := H (p.numerator.coeff j.val)
  let denominator := H p.denominator
  let F := convolutionSeparated q
  let route := sturmPrefixPairGate (2 ^ q * 2 ^ q)
    (layout.numerator + j.val * layout.stride) layout.denominator
  have hInput := sturmPrefixPairGate_pack (S.contents input S.depth)
    (polynomialPrefixBits numerator) (polynomialPrefixBits denominator) (h.1 j) h.2
  change (S.routeInto F route).contents input _ bit.val = _
  rw [LayerSchedule.routeInto_contents, hInput, ← LayerSchedule.eval_eq_contents,
    convolutionSeparated_eval]
  change polynomialPrefixBits (H (p.numerator.coeff j.val) * H p.denominator) bit =
    polynomialPrefixBits (H (p.numerator.coeff j.val * p.denominator)) bit
  rw [map_mul]

end RelativizedClasses
