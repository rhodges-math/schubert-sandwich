import SchubertSandwich.Paper.ConditionalTargetEndpoint
import SchubertSandwich.RelativizedClasses.IndexedRootApproximation

/-! # Selecting an approximate root for a real elimination endpoint -/

noncomputable section

namespace Sandwich

open PolynomialSystems RelativizedClasses Polynomial

/-- The coefficient width bound includes all of the coefficient's magnitude bits. -/
theorem abs_lt_two_pow_of_width {a : ℤ} {w : ℕ}
    (hw : integerMagnitudeWidth a ≤ w) : a.natAbs < 2 ^ w := by
  have hlow : a.natAbs < 2 ^ (a.natAbs.log2 + 1) := by
    simpa only [Nat.log2_eq_log_two] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) a.natAbs
  exact hlow.trans_le (Nat.pow_le_pow_right Nat.zero_lt_two hw)

/-- The original integral output polynomial is given to the root algorithm in its dense
coefficient form, at the stated precision. -/
def endpointRootData (p : Polynomial ℤ) (hp : p ≠ 0) (w precision : ℕ)
    (hw : ∀ i, integerMagnitudeWidth (p.coeff i) ≤ w) : RootApproximationData where
  degree := p.natDegree
  coefficientBits := w
  precision := precision
  coefficient i := p.coeff i.val
  coefficient_fits i := abs_lt_two_pow_of_width (hw i.val)
  leading_ne_zero := leadingCoeff_ne_zero.mpr hp

/-- The dense coefficient word describes the same polynomial over the complex numbers. -/
theorem endpointRootData_polynomial (p : Polynomial ℤ) (hp : p ≠ 0)
    (w precision : ℕ) (hw : ∀ i, integerMagnitudeWidth (p.coeff i) ≤ w) :
    (endpointRootData p hp w precision hw).polynomial = p.map (Int.castRingHom ℂ) := by
  classical
  ext j
  simp only [RootApproximationData.polynomial, endpointRootData, finsetSum_coeff, coeff_monomial,
    coeff_map, Int.coe_castRingHom]
  by_cases hj : j ≤ p.natDegree
  · let i : Fin (p.natDegree + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    rw [Finset.sum_eq_single i]
    · simp [i]
    · intro k _ hki
      have hk : k.val ≠ j := fun h => hki (Fin.ext h)
      simp [hk]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  · simp only [p.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_not_ge hj), Int.cast_zero]
    exact Finset.sum_eq_zero fun i _ => ite_eq_right (by
      have hi := i.isLt
      omega)

end Sandwich
