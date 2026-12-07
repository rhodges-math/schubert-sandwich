import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.Shift
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.AddressPredicates

/-! # Coefficient addresses in active resultant columns -/

namespace PolynomialSystems

open MvPolynomial

variable {n : ℕ} {K : Type*} [CommRing K]

/-- In an equation column, subtract the pivot monomial before comparing the
remaining shift with the requested output monomial. -/
theorem affineResultantEntry_equationAddress {base : ℕ} (hb : 1 < base) (f : Fin n → MvPolynomial
    (Fin n) K)
    (d : ℕ) (u : Option (Fin n) → K) (row col : Fin (base ^ n))
    (hr : exponentAddressDegree n base row.val ≤ affineResultantDegree n d)
    (hc : exponentAddressDegree n base col.val ≤ affineResultantDegree n d)
    (h : (resultantExcessCoordinates (exponentAtAddress (n := n) base col.val) d).Nonempty) :
    let i : Fin n := ⟨resultantAddressPivot n base d col.val,
      (resultantAddressPivot_lt_iff n base d col.val).mpr h⟩
    let shift := col.val - d * base ^ i.val
    affineResultantMatrix f d u (truncatedExponentAtAddress row.val hr)
      (truncatedExponentAtAddress col.val hc) =
      if exponentAtAddress (n := n) base shift ≤ exponentAtAddress base row.val then
        (f i).coeff (exponentAtAddress base (row.val - shift))
      else 0 := by
  intro i shift
  let c := exponentAtAddress (n := n) base col.val
  let r := exponentAtAddress (n := n) base row.val
  have hi : i = resultantPivot c d h :=
    Fin.ext (resultantAddressPivot_eq_pivot n base d col.val h)
  have hs : exponentAtAddress (n := n) base shift = c - Finsupp.single i d := by
    have hiD : d ≤ c (resultantPivot c d h) := resultantPivot_degree h
    exact exponentAtAddress_sub_pivot hb col i (hi.symm ▸ hiD)
  rw [affineResultantMatrix_equation_entry f d u _ _ h]
  change (if c - Finsupp.single (resultantPivot c d h) d ≤ r then
      (f (resultantPivot c d h)).coeff (r - (c - Finsupp.single (resultantPivot c d h) d))
      else 0) = _
  rw [← hi, ← hs]
  by_cases hsR : exponentAtAddress (n := n) base shift ≤ r
  · rw [ite_eq_left hsR, ite_eq_left hsR]
    let s : Fin (base ^ n) := ⟨shift, (Nat.sub_le _ _).trans_lt col.isLt⟩
    exact congrArg (fun e => (f i).coeff e) (exponentAtAddress_sub hb row s hsR).symm
  · rw [ite_eq_right hsR, ite_eq_right hsR]

/-- Without an equation pivot, the active column reads the affine linear form
at the difference of the two dense addresses. -/
theorem affineResultantEntry_linearAddress {base : ℕ} (hb : 1 < base) (f : Fin n → MvPolynomial
    (Fin n) K)
    (d : ℕ) (u : Option (Fin n) → K) (row col : Fin (base ^ n))
    (hr : exponentAddressDegree n base row.val ≤ affineResultantDegree n d)
    (hc : exponentAddressDegree n base col.val ≤ affineResultantDegree n d)
    (h : ¬ (resultantExcessCoordinates (exponentAtAddress (n := n) base col.val) d).Nonempty) :
    affineResultantMatrix f d u (truncatedExponentAtAddress row.val hr)
      (truncatedExponentAtAddress col.val hc) =
      if exponentAtAddress (n := n) base col.val ≤ exponentAtAddress base row.val then
        (resultantLinear u).coeff (exponentAtAddress base (row.val - col.val))
      else 0 := by
  rw [affineResultantMatrix_linear_entry f d u _ _ h]
  let r := exponentAtAddress (n := n) base row.val
  let c := exponentAtAddress (n := n) base col.val
  change (if c ≤ r then (resultantLinear u).coeff (r - c) else 0) = _
  by_cases hcr : c ≤ r
  · rw [ite_eq_left hcr, ite_eq_left hcr, exponentAtAddress_sub hb row col hcr]
  · rw [ite_eq_right hcr, ite_eq_right hcr]

end PolynomialSystems
