import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.AugmentedLayout
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Symbolic.AddressBounds
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.EndpointBounds

/-! # A common interpolation budget for packed Sturm row arithmetic -/

namespace RelativizedClasses

open PolynomialSystems
open scoped Polynomial

private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ

/-- All tagged frames of a given maximum order share one sample magnitude and
one signed division width. -/
theorem SturmGridBounds.ofOrderDegreeWeight {vars : ℕ} {base : ℕ} (hb : 1 < base)
    (t : SturmMatrixTag) (p r : (Coeff vars)[X]) {order B W : ℕ}
    (ht : t.order ≤ order) (hB : (order + 1) * B < base)
    (hp : (mvTotalDegreeMeasure (Fin vars) ℤ).polyCoeffDegree p ≤ B)
    (hr : (mvTotalDegreeMeasure (Fin vars) ℤ).polyCoeffDegree r ≤ B)
    (hpW : ((intMagnitudeMeasure.mvCoefficients (Fin vars)).polyCoefficients).weight p ≤ 2 ^ W)
    (hrW : ((intMagnitudeMeasure.mvCoefficients (Fin vars)).polyCoefficients).weight r ≤ 2 ^ W) :
    SturmGridBounds base t p r (sturmTaggedSampleBits order W (base ^ vars)) := by
  have ht' : t.order ≤ order + 1 := ht.trans (Nat.le_succ _)
  have hDegree : t.order * B < base := (Nat.mul_le_mul_right _ ht').trans_lt hB
  have hB' : B < base := (Nat.le_mul_of_pos_left _ (Nat.succ_pos order)).trans_lt hB
  have h := SturmGridBounds.ofDegreeWeight base hb t p r B W hB' hDegree hp hr hpW hrW
  refine ⟨h.entry, h.determinant, ?_⟩
  intro slot i
  have hm : sturmTaggedSampleBits t.order W (base ^ vars) ≤ sturmTaggedSampleBits order W
    (base ^ vars) :=
    Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul ht ht) (Nat.mul_le_mul_left W ht)) _
  exact (h.sample slot i).trans (pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hm)

/-- The padded coefficient and matrix addresses both fit with the same
interpolation exponent. -/
theorem sturmArithmeticAddress_lt {a q k : ℕ} (hk : WithinExponent a k) (hq : 6 * a + 9 ≤ q) :
    k + 1 < 2 ^ q :=
  hk.succ.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega : a + 1 < q))

/-- Every matrix of the bounded order has a complete arithmetic certificate
at the common grid and word width. -/
theorem SturmPrefixArithmeticBounds.ofDegreeWeight {vars q base count order B W a : ℕ}
    (t : SturmMatrixTag) (p r : SymbolicSturmRow (Coeff vars))
    (hb : 1 < base) (hB : (order + 1) * B < base) (ht : t.order ≤ order)
    (hq : 6 * a + 9 ≤ q)
    (ho : WithinExponent a order) (hw : WithinExponent a W) (hg : WithinExponent a (base ^ vars))
    (hpd : p.numerator.natDegree < count) (hrd : r.numerator.natDegree < count)
    (hp : p.FitsDegree (mvTotalDegreeMeasure (Fin vars) ℤ) B)
    (hr : r.FitsDegree (mvTotalDegreeMeasure (Fin vars) ℤ) B)
    (hpW : p.FitsWeight (intMagnitudeMeasure.mvCoefficients (Fin vars)) (2 ^ W))
    (hrW : r.FitsWeight (intMagnitudeMeasure.mvCoefficients (Fin vars)) (2 ^ W)) :
    SturmPrefixArithmeticBounds q base count (sturmTaggedSampleBits order W (base ^ vars))
      t p r := by
  refine ⟨by omega, (sturmArithmeticAddress_lt (ho.narrow ht) hq).le, hb,
    (sturmArithmeticAddress_lt hg hq).le, hpd, hrd, ?_, ?_⟩
  · exact SturmGridBounds.ofOrderDegreeWeight hb t p.numerator r.numerator ht hB hp.1 hr.1
      hpW.1 hrW.1
  · exact (sturmTaggedDivisionCapacity_lt ho hw hg).trans_le (Nat.pow_le_pow_right (by decide) hq)

end RelativizedClasses
