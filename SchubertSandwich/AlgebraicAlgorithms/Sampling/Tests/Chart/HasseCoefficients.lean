import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.Chart.HasseNumerator
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Flat.UnivariateChart
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Flat.ResultantAddresses
import Mathlib.Algebra.Polynomial.HasseDeriv

/-! # The low-digit quotient is the Hasse derivative over the base polynomial ring -/

namespace PolynomialSystems

open MvPolynomial
open scoped Polynomial

/-- The base-variable coefficient passes through a scalar binomial multiplier. -/
theorem hasseDeriv_baseCoeff {b : ℕ} (p : Polynomial (MvPolynomial (Fin b) ℤ))
    (order j : ℕ) (e : Fin b →₀ ℕ) :
    ((Polynomial.hasseDeriv order p).coeff j).coeff e =
      ((j + order).choose order : ℤ) * (p.coeff (j + order)).coeff e := by
  rw [Polynomial.hasseDeriv_coeff, ← nsmul_eq_mul]
  change (coeffAddMonoidHom e) ((j + order).choose order • p.coeff (j + order)) = _
  rw [map_nsmul, nsmul_eq_mul]
  rfl

/-- Lowering the chart parameter exponent does not increase total degree after flattening. -/
theorem flattenUnivariate_hasseDegree_le {b : ℕ}
    (p : Polynomial (MvPolynomial (Fin b) ℤ)) (order : ℕ) :
    (flattenUnivariate b (Polynomial.hasseDeriv order p)).totalDegree ≤
      (flattenUnivariate b p).totalDegree := by
  apply Finset.sup_le
  intro a ha
  let lifted := a.tail.cons (a 0 + order)
  have hCoeff : (flattenUnivariate b (Polynomial.hasseDeriv order p)).coeff
      (a.tail.cons (a 0)) ≠ 0 := by
    rw [Finsupp.cons_tail]
    exact mem_support_iff.mp ha
  rw [flattenUnivariate_coeff, hasseDeriv_baseCoeff] at hCoeff
  have hLifted : lifted ∈ (flattenUnivariate b p).support := by
    apply mem_support_iff.mpr
    change (flattenUnivariate b p).coeff (a.tail.cons (a 0 + order)) ≠ 0
    rw [flattenUnivariate_coeff]
    intro hz
    exact hCoeff (by rw [hz, mul_zero])
  have hab : a ≤ lifted := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · show a 0 ≤ a 0 + order
      exact Nat.le_add_right _ _
    · exact le_rfl
  have hd := Finsupp.degree_mono hab
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum] at hd
  have hTotal := le_totalDegree hLifted
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at hTotal
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact hd.trans hTotal

private theorem baseCoeff_zero_of_high_digit {b base : ℕ}
    (p : Polynomial (MvPolynomial (Fin b) ℤ))
    (hp : (flattenUnivariate b p).totalDegree < base) {j : ℕ} (hj : base ≤ j)
    (e : Fin b →₀ ℕ) : (p.coeff j).coeff e = 0 := by
  rw [← flattenUnivariate_coeff]
  by_contra! h
  have hd := le_totalDegree (mem_support_iff.mpr h)
  have hDigit : j ≤ (flattenUnivariate b p).totalDegree :=
    truncatedExponent_coordinate_le ⟨e.cons j, hd⟩ 0
  omega

open RelativizedClasses in
/-- At a chart address the guarded quotient is exactly the corresponding Hasse coefficient. -/
theorem chartHasseQuotient_at {b base : ℕ} (hb : 1 < base)
    (p : Polynomial (MvPolynomial (Fin b) ℤ))
    (hp : (flattenUnivariate b p).totalDegree < base) (order j : ℕ) (hj : j < base)
    (e : Fin b →₀ ℕ) (he : ∀ i, e i < base) :
    chartHasseNumerator (radixPolynomial base (flattenUnivariate b p)) (base ^ (b + 1))
      base order (radixExponent base (e.cons j)) / (order.factorial : ℤ) =
      ((Polynomial.hasseDeriv order p).coeff j).coeff e := by
  let n := radixExponent base (e.cons j)
  have hDigit (j' : ℕ) (hj' : j' < base) (i : Fin (b + 1)) : e.cons j' i < base :=
    Fin.cases hj' he i
  have hCount : n < base ^ (b + 1) := radixExponent_lt hb _ (hDigit j hj)
  have hMod : n % base = j := by
    unfold n
    rw [radixExponent_cons, Nat.add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
  change chartHasseNumerator _ _ _ _ n / _ = _
  unfold chartHasseNumerator
  rw [hMod, hasseDeriv_baseCoeff]
  by_cases hShift : j + order < base
  · have hAddr : n + order = radixExponent base (e.cons (j + order)) := by
      unfold n
      rw [radixExponent_cons, radixExponent_cons]
      omega
    rw [ite_eq_left ⟨hCount, hShift⟩, hAddr,
      coeff_radixPolynomial base hb _ hp _ (hDigit _ hShift), flattenUnivariate_coeff,
      Nat.descFactorial_eq_factorial_mul_choose, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
    apply Int.mul_ediv_cancel_left
    exact_mod_cast (Nat.factorial_pos order).ne'
  · rw [ite_eq_right (fun h => hShift h.2), baseCoeff_zero_of_high_digit p hp (Nat.le_of_not_gt
    hShift) e,
      Int.zero_ediv, mul_zero]

private theorem lowDigitAddress {n base : ℕ} (hb : 1 < base) (d : Fin (base ^ (n + 1))) :
    radixExponent base ((exponentAtAddress (n := n) base (d.val / base)).cons (d.val % base))
      = d.val := by
  have hPos : 0 < base := by omega
  have hDiv : d.val / base < base ^ n :=
    (Nat.div_lt_iff_lt_mul hPos).mpr (by simpa only [Nat.pow_succ] using d.isLt)
  rw [radixExponent_cons, radixExponent_exponentAtAddress hb ⟨d.val / base, hDiv⟩]
  exact Nat.mod_add_div d.val base

open RelativizedClasses in
/-- Every dense quotient agrees with the corresponding coefficient of the flattened Hasse
derivative. -/
theorem chartHasseQuotient_radixCoeff {b base : ℕ} (hb : 1 < base)
    (p : Polynomial (MvPolynomial (Fin b) ℤ)) (hp : (flattenUnivariate b p).totalDegree < base)
    (order d : ℕ) :
    chartHasseNumerator (radixPolynomial base (flattenUnivariate b p)) (base ^ (b + 1))
      base order d / (order.factorial : ℤ) =
      (radixPolynomial base (flattenUnivariate b (Polynomial.hasseDeriv order p))).coeff d := by
  have hp' : (flattenUnivariate b (Polynomial.hasseDeriv order p)).totalDegree < base :=
    (flattenUnivariate_hasseDegree_le p order).trans_lt hp
  by_cases h : d < base ^ (b + 1)
  · let e := exponentAtAddress (n := b) base (d / base)
    let j := d % base
    have hPos : 0 < base := by omega
    have he (i : Fin b) : e i < base := exponentAtAddress_lt hPos _ i
    have hj : j < base := Nat.mod_lt _ hPos
    have hd : radixExponent base (e.cons j) = d := lowDigitAddress hb ⟨d, h⟩
    have hDigit (i : Fin (b + 1)) : e.cons j i < base := Fin.cases hj he i
    rw [← hd, coeff_radixPolynomial base hb _ hp' _ hDigit, flattenUnivariate_coeff]
    exact chartHasseQuotient_at hb p hp order j hj e he
  · have hDeg := (natDegree_radixPolynomial_lt base hb _ hp').trans_le (Nat.le_of_not_gt h)
    rw [chartHasseNumerator, ite_eq_right (fun hh => h hh.1),
      Int.zero_ediv, Polynomial.coeff_eq_zero_of_natDegree_lt hDeg]

end PolynomialSystems
