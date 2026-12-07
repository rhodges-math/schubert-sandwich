import SchubertSandwich.AlgebraicAlgorithms.Algebra.Polynomials.ChartCoefficientInputs
import SchubertSandwich.AlgebraicAlgorithms.Algebra.RectangularPowerFactors

/-! # Exact parallel products in the homogenized chart -/

namespace RelativizedClasses

open PolynomialSystems
open scoped Polynomial BigOperators

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The first factor carries the coefficient, while the other factors form
padded blocks of powers of the chart's coordinate polynomials. -/
noncomputable def chartSubstitutionFactor {q : ℕ} (n base degree : ℕ)
    (coefficients : ℕ → ℕ → (Word q)[X]) (coordinate : ℕ → (Word q)[X])
    (row term factor : ℕ) : (Word q)[X] :=
  if factor = 0 then
    if term < base ^ n ∧ exponentAddressDegree n base term ≤ degree then coefficients row
      term else 0
  else rectangularPowerFactor (n + 1) (degree + 1) coordinate
    (chartCoordinatePower n base degree term) (factor - 1)

private theorem chartSubstitutionFactorGate_eval {q : ℕ} (n base degree : ℕ)
    (coefficients : ℕ → ℕ → (Word q)[X]) (coordinate : ℕ → (Word q)[X])
    (row term factor : Fin (2 ^ q)) (bit : Fin (2 ^ q * 2 ^ q)) :
    (chartSubstitutionFactorGate q n base degree row.val term.val factor.val bit.val).eval
      ((chartSubstitutionSource q n).contents (chartSubstitutionInputs coefficients coordinate) 0) =
      polynomialPrefixBits
        (chartSubstitutionFactor n base degree coefficients coordinate row.val term.val
          factor.val) bit := by
  unfold chartSubstitutionFactorGate chartSubstitutionFactor
  by_cases h : factor.val = 0
  · rw [ite_eq_left h, ite_eq_left h]
    by_cases hTerm : term.val < base ^ n ∧ exponentAddressDegree n base term.val ≤ degree
    · rw [ite_eq_left hTerm, ite_eq_left hTerm, AddressedGate.eval]
      exact chartSubstitutionInputs_coeff coefficients coordinate row term bit
    · rw [ite_eq_right hTerm, ite_eq_right hTerm, AddressedGate.eval, polynomialPrefixBits_zero]
  · rw [ite_eq_right h, ite_eq_right h]
    let step := factor.val - 1
    let c := step / (degree + 1)
    let j := step % (degree + 1)
    have hRect : c < n + 1 ↔ step < (n + 1) * (degree + 1) :=
      Nat.div_lt_iff_lt_mul (Nat.succ_pos _)
    unfold rectangularPowerFactor
    by_cases hIndex : c < n + 1 ∧ j < chartCoordinatePower n base degree term.val c
    · have hR : step < (n + 1) * (degree + 1) ∧ j < chartCoordinatePower n base degree term.val c :=
        ⟨hRect.mp hIndex.1, hIndex.2⟩
      rw [ite_eq_left hIndex, ite_eq_left hR, AddressedGate.eval]
      exact chartSubstitutionInputs_coord coefficients coordinate ⟨c, hIndex.1⟩ bit
    · have hR : ¬(step < (n + 1) * (degree + 1) ∧ j < chartCoordinatePower n base degree
      term.val c) :=
        fun hR => hIndex ⟨hRect.mpr hR.1, hR.2⟩
      rw [ite_eq_right hIndex, ite_eq_right hR, AddressedGate.eval, polynomialPrefixBits_one]

/-- The output prefixes sum the products formed by the chart factors. -/
theorem chartSubstitutionSchedule_eval {q : ℕ} (n base degree : ℕ)
    (coefficients : ℕ → ℕ → (Word q)[X]) (coordinate : ℕ → (Word q)[X])
    (row : Fin (2 ^ q)) (bit : Fin (2 ^ q * 2 ^ q)) :
    let C := chartSubstitutionSchedule q n base degree
    let f := chartSubstitutionFactor n base degree coefficients coordinate row.val
    C.contents (chartSubstitutionInputs coefficients coordinate) C.depth
      (row.val * (densePolynomialSumBank q q).width + bit.val) =
        polynomialPrefixBits (∑ t : Fin (2 ^ q), ∏ j ∈ Finset.range (2 ^ q), f t.val j) bit := by
  intro C f
  exact polynomialProductSums_routedContents (chartSubstitutionInputs coefficients coordinate)
    (chartSubstitutionFactor n base degree coefficients coordinate)
    (chartSubstitutionFactorGate_eval n base degree coefficients coordinate) row bit

end RelativizedClasses
