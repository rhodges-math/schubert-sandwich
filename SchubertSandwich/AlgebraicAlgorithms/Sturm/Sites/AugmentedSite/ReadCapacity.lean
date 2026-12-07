import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Capacity.Core
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.ReadLocal
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.ReadPivots

/-! # Use the common Sturm precision for the physical site readers -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ
private abbrev D (vars : ℕ) := mvTotalDegreeMeasure (Fin vars) ℤ
private noncomputable abbrev M (vars : ℕ) := intMagnitudeMeasure.mvCoefficients (Fin vars)

/-- A common-factor or pivot prefix uses the shared column grid and interpolation width. -/
theorem sturmSitePivotSchedule_columnPrefix {S : LayerSchedule} {q vars base cap B W slack : ℕ}
    {a b : SturmRowPrefixLayout} {p r : SymbolicSturmRow (Coeff vars)}
    (h : SturmColumnPrecisionBounds q base vars cap B W slack)
    (hp : SturmRowBounds.InColumn (D vars) (M vars) p cap B W)
    (hr : SturmRowBounds.InColumn (D vars) (M vars) r cap B W)
    (m n j : Fin cap) (common secondZero : Bool) (input : Fin S.literalCount → Bool)
    (ha : a.Reads q base (sturmColumnPrefixCount cap) (S.contents input S.depth) p)
    (hb : b.Reads q base (sturmColumnPrefixCount cap) (S.contents input S.depth) r)
    (bit : Fin (2 ^ q * 2 ^ q)) :
    let ec := base ^ vars
    let samples := sturmColumnSampleBits vars cap W base
    let C := sturmSitePivotSchedule S q (sturmColumnPrefixCount cap) ec (integerGridDeterminantWidth
      ec samples)
      m.val n.val j.val common secondZero a b
    C.contents input C.depth bit.val =
      polynomialPrefixBits (radixWordPolynomial base
        (if common then p.commonFactorTest r m.val n.val j.val secondZero else p.pivotTest r
          m.val n.val j.val))
        bit :=
  sturmSitePivotSchedule_prefix common secondZero input ha hb (h.frame hp hr false m n j.val) bit

/-- The two normalized rows and the quotient frame all use the same precision envelope. -/
theorem sturmSiteLocalSchedule_columnPrefix {S : LayerSchedule} {q vars base cap B W slack : ℕ}
    {a b : SturmRowPrefixLayout} {p r : SymbolicSturmRow (Coeff vars)}
    (h : SturmColumnPrecisionBounds q base vars cap B W slack)
    (hp : SturmRowBounds.InColumn (D vars) (M vars) p cap B W)
    (hr : SturmRowBounds.InColumn (D vars) (M vars) r cap B W)
    (m n u v w : Fin cap)
    (hNorm : ∀ j : Fin cap, SturmRowBounds.InColumn (D vars) (M vars)
      (p.normalizedAt r m.val n.val j.val) cap B W)
    (input : Fin S.literalCount → Bool)
    (ha : a.Reads q base (sturmColumnPrefixCount cap) (S.contents input S.depth) p)
    (hb : b.Reads q base (sturmColumnPrefixCount cap) (S.contents input S.depth) r)
    (bit : Fin (2 ^ q * 2 ^ q)) :
    let ec := base ^ vars
    let samples := sturmColumnSampleBits vars cap W base
    let C := sturmSiteLocalSchedule S q (sturmColumnPrefixCount cap) ec (integerGridDeterminantWidth
      ec samples)
      m.val n.val u.val v.val w.val a b
    C.contents input C.depth bit.val =
      polynomialPrefixBits (radixWordPolynomial base (sturmLocalDegreeTest p r m.val n.val u.val
        v.val w.val)) bit := by
  have hThree : 3 ≤ 2 ^ q := by
    have hc := h.count_lt
    unfold sturmColumnPrefixCount at hc
    omega
  have hPower : w.val < sturmColumnPrefixCount cap := by
    have hw := w.isLt
    unfold sturmColumnPrefixCount
    omega
  exact sturmSiteLocalSchedule_prefix input ha hb (h.frame hp hr false m n u.val)
    (h.frame hp hr false m n v.val) (h.frame (hNorm u).neg (hNorm v) true u v 0)
    h.count_lt hThree hPower bit

end RelativizedClasses
