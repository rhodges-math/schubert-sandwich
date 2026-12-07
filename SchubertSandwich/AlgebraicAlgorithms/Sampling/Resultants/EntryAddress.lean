import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.ShiftedAddresses
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Padded.ResultantMatrix

/-! # The register source of a padded resultant matrix entry -/

namespace PolynomialSystems

open MvPolynomial

/-- A matrix entry is a constant or a coefficient read from one of its two input banks. -/
inductive ResultantEntryAddress
  | zero
  | one
  | equation (index coefficient : ℕ)
  | linear (coefficient : ℕ)

/-- Use the total-degree mask, the least equation pivot, and a digitwise comparison. -/
noncomputable def resultantEntryAddress (n base d row col : ℕ) : ResultantEntryAddress := by
  classical
  let D := affineResultantDegree n d
  exact if exponentAddressDegree n base row ≤ D then
    if exponentAddressDegree n base col ≤ D then
      let i := resultantAddressPivot n base d col
      if i < n then
        let shift := col - d * base ^ i
        if exponentAtAddress (n := n) base shift ≤ exponentAtAddress base row then
          .equation i (row - shift)
        else .zero
      else if exponentAtAddress (n := n) base col ≤ exponentAtAddress base row then
        .linear (row - col)
      else .zero
    else .zero
  else if exponentAddressDegree n base col ≤ D then .zero
  else if row = col then .one else .zero

open scoped Classical in
/-- Read the coefficient selected by the matrix-entry address. -/
noncomputable def ResultantEntryAddress.read {n : ℕ} {K : Type*} [CommRing K] (base : ℕ)
    (f : Fin n → MvPolynomial (Fin n) K) (u : Option (Fin n) → K) :
    ResultantEntryAddress → K
  | .zero => 0
  | .one => 1
  | .equation i c => if h : i < n then (f ⟨i, h⟩).coeff (exponentAtAddress base c) else 0
  | .linear c => (resultantLinear u).coeff (exponentAtAddress base c)

/-- The dense entry router reads the exact coefficient in the resultant matrix. -/
theorem resultantEntryAddress_read {n base : ℕ} {K : Type*} [CommRing K] (hb : 1 < base)
    (f : Fin n → MvPolynomial (Fin n) K) (d : ℕ) (u : Option (Fin n) → K)
    (row col : Fin (base ^ n)) :
    (resultantEntryAddress n base d row.val col.val).read base f u =
      paddedAffineResultantMatrix base f d u row col := by
  classical
  unfold resultantEntryAddress paddedAffineResultantMatrix
  by_cases hr : exponentAddressDegree n base row.val ≤ affineResultantDegree n d
  · rw [ite_eq_left hr, dite_eq_left hr]
    by_cases hc : exponentAddressDegree n base col.val ≤ affineResultantDegree n d
    · rw [ite_eq_left hc, dite_eq_left hc]
      let p := resultantAddressPivot n base d col.val
      by_cases hp : p < n
      · rw [ite_eq_left hp]
        let h := (resultantAddressPivot_lt_iff n base d col.val).mp hp
        rw [affineResultantEntry_equationAddress hb f d u row col hr hc h]
        dsimp only
        split
        · rw [ResultantEntryAddress.read, dite_eq_left hp]
        · rfl
      · rw [ite_eq_right hp]
        have h := fun h => hp ((resultantAddressPivot_lt_iff n base d col.val).mpr h)
        rw [affineResultantEntry_linearAddress hb f d u row col hr hc h]
        split <;> rfl
    · rw [ite_eq_right hc, dite_eq_right hc]
      rfl
  · rw [ite_eq_right hr, dite_eq_right hr]
    by_cases hc : exponentAddressDegree n base col.val ≤ affineResultantDegree n d
    · rw [ite_eq_left hc, ite_eq_left hc]
      rfl
    · rw [ite_eq_right hc, ite_eq_right hc]
      by_cases h : row = col
      · subst col
        simp only [ite_true, ResultantEntryAddress.read]
      · have hv : row.val ≠ col.val := fun hv => h (Fin.ext hv)
        rw [ite_eq_right hv, ite_eq_right h]
        rfl

end PolynomialSystems
