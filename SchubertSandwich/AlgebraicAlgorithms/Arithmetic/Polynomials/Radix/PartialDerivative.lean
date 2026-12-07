import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.Shift
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.Polynomial
import SchubertSandwich.PolynomialSystems.Roadmaps.PowerDeformation
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! # Dense radix coefficients of a partial derivative -/

namespace PolynomialSystems

open MvPolynomial

/-- A partial derivative reads one shifted coefficient and multiplies by
the corresponding exponent, with zero at the boundary of the digit box. -/
theorem coeff_radixPartialDerivative {n base : ℕ} (hb : 1 < base)
    (p : MvPolynomial (Fin n) ℤ) (hp : p.totalDegree < base)
    (i : Fin n) (j : Fin (base ^ n)) :
    (radixPolynomial base (pderiv i p)).coeff j.val =
      if j.val / base ^ i.val % base + 1 < base then
        (radixPolynomial base p).coeff (j.val + base ^ i.val) *
          (j.val / base ^ i.val % base + 1 : ℕ)
      else 0 := by
  classical
  let e := exponentAtAddress (n := n) base j.val
  let f := e + Finsupp.single i 1
  have hp' : (pderiv i p).totalDegree < base :=
    (totalDegree_pderiv_le_pred p i le_rfl).trans_lt ((Nat.sub_le _ _).trans_lt hp)
  have he := radixExponent_exponentAtAddress hb j
  have hD (k : Fin n) : e k < base := exponentAtAddress_lt (by omega) _ k
  have hRead :
      (radixPolynomial base (pderiv i p)).coeff j.val = (pderiv i p).coeff e :=
    he ▸ coeff_radixPolynomial base hb _ hp' e hD
  rw [hRead, MvPolynomial.coeff_pderiv]
  change p.coeff f * ((e i + 1 : ℕ) : ℤ) =
    if e i + 1 < base then
      (radixPolynomial base p).coeff (j.val + base ^ i.val) * ((e i + 1 : ℕ) : ℤ)
    else 0
  by_cases hi : e i + 1 < base
  · rw [ite_eq_left hi]
    have hF (k : Fin n) : f k < base := by
      by_cases hk : k = i
      · subst k
        simpa only [f, Finsupp.add_apply, Finsupp.single_eq_same] using hi
      · have hZero : Finsupp.single i (1 : ℕ) k = 0 := Finsupp.single_eq_of_ne hk
        simpa only [f, Finsupp.add_apply, hZero, Nat.add_zero] using hD k
    have hAddr : radixExponent base f = j.val + base ^ i.val := by
      rw [show f = e + Finsupp.single i 1 from rfl, radixExponent_add, radixExponent_single,
        he, one_mul]
    rw [← hAddr, coeff_radixPolynomial base hb p hp f hF]
  · rw [ite_eq_right hi]
    have hZero : p.coeff f = 0 := by
      by_contra h
      have hSupp := mem_support_iff.mpr h
      have hf : f i ≤ p.totalDegree := truncatedExponent_coordinate_le ⟨f, le_totalDegree hSupp⟩ i
      have h' : f i = e i + 1 := by simp only [f, Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    rw [hZero, zero_mul]

end PolynomialSystems
