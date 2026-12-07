import SchubertSandwich.PolynomialSystems.Elimination.PolynomialSystemLine
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Flat.UnivariateChart
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Flat.ResultantAddresses
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.DenseExponentFrame

/-! # Coefficients of the inner feasibility interpolation -/

namespace PolynomialSystems

open MvPolynomial

/-- The feasibility interpolation has only constant and linear parameter coefficients. -/
theorem polynomialLine_coeff_coeff {n : ℕ} (p r : MvPolynomial (Fin n) ℤ)
    (e : Fin n →₀ ℕ) (j : ℕ) :
    ((polynomialLine p r).coeff e).coeff j =
      if j = 0 then p.coeff e else if j = 1 then r.coeff e - p.coeff e else 0 := by
  simp only [polynomialLine, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul,
    MvPolynomial.coeff_sub, coeff_map]
  rw [← map_sub Polynomial.C, mul_comm Polynomial.X, Polynomial.coeff_add,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  by_cases h0 : j = 0
  · subst j
    simp
  · simp [h0]

/-- Flatten the feasibility line with its parameter in the first exponent coordinate. -/
noncomputable def flatPolynomialLine {n : ℕ} (p r : MvPolynomial (Fin n) ℤ) :
    MvPolynomial (Fin (n + 1)) ℤ :=
  flattenUnivariate n (Polynomial.C p + Polynomial.C (r - p) * Polynomial.X)

/-- The flattening preserves all coefficients of the original interpolation. -/
theorem flatPolynomialLine_coeff {n : ℕ} (p r : MvPolynomial (Fin n) ℤ)
    (e : Fin n →₀ ℕ) (j : ℕ) :
    (flatPolynomialLine p r).coeff (e.cons j) = ((polynomialLine p r).coeff e).coeff j := by
  rw [flatPolynomialLine, flattenUnivariate_coeff, polynomialLine_coeff_coeff, Polynomial.coeff_add,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  by_cases h0 : j = 0
  · subst j
    simp
  · by_cases h1 : j = 1 <;> simp [h0, h1]

/-- Adding the parameter costs at most one unit of total degree. -/
theorem flatPolynomialLine_degree_le {n : ℕ} (p r : MvPolynomial (Fin n) ℤ) :
    (flatPolynomialLine p r).totalDegree ≤ max p.totalDegree r.totalDegree + 1 := by
  apply Finset.sup_le
  intro e hmem
  let j := e 0
  have hnz : (flatPolynomialLine p r).coeff (e.tail.cons j) ≠ 0 := by
    rw [show e.tail.cons j = e from Finsupp.cons_tail e]
    exact mem_support_iff.mp hmem
  rw [flatPolynomialLine_coeff, polynomialLine_coeff_coeff] at hnz
  have hsum : e.sum (fun _ k => k) = j + e.tail.sum (fun _ k => k) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl),
      Fin.sum_univ_succ]
    rfl
  change e.sum (fun _ k => k) ≤ _
  rw [hsum]
  by_cases h0 : j = 0
  · rw [ite_eq_left h0] at hnz
    rw [h0, Nat.zero_add]
    exact (le_totalDegree (mem_support_iff.mpr hnz)).trans
      ((le_max_left _ _).trans (Nat.le_succ _))
  · rw [ite_eq_right h0] at hnz
    have h1 : j = 1 := by
      by_contra h
      exact hnz (ite_eq_right h)
    rw [ite_eq_left h1] at hnz
    have hdeg : e.tail.sum (fun _ k => k) ≤ max p.totalDegree r.totalDegree := by
      by_cases hp : p.coeff e.tail = 0
      · have hr : r.coeff e.tail ≠ 0 := by simpa only [hp, sub_zero] using hnz
        exact (le_totalDegree (mem_support_iff.mpr hr)).trans (le_max_right _ _)
      · exact (le_totalDegree (mem_support_iff.mpr hp)).trans (le_max_left _ _)
    omega

/-- A dense radix read separates the parameter digit from the spatial exponent. -/
theorem radixPolynomial_flatPolynomialLine_coeff {n base : ℕ} (hb : 1 < base)
    (p r : MvPolynomial (Fin n) ℤ) (hp : p.totalDegree < base) (hr : r.totalDegree < base)
    (hLine : (flatPolynomialLine p r).totalDegree < base) (index : ℕ) :
    (radixPolynomial base (flatPolynomialLine p r)).coeff index =
      if index % base = 0 then (radixPolynomial base p).coeff (index / base)
      else if index % base = 1 then
        (radixPolynomial base r).coeff (index / base) - (radixPolynomial base p).coeff
          (index / base)
      else 0 := by
  have hpos : 0 < base := by omega
  by_cases hindex : index < base ^ (n + 1)
  · have hdiv : index / base < base ^ n := by
      apply (Nat.div_lt_iff_lt_mul hpos).mpr
      simpa only [pow_succ] using hindex
    let j := index % base
    let e := exponentAtAddress (n := n) base (index / base)
    have he (i : Fin n) : e i < base := exponentAtAddress_lt hpos _ i
    have hdec : radixExponent base e = index / base :=
      radixExponent_exponentAtAddress hb ⟨index / base, hdiv⟩
    have hAddr : radixExponent base (e.cons j) = index := by
      rw [radixExponent_cons, hdec]
      exact Nat.mod_add_div index base
    have hDigits (i : Fin (n + 1)) : e.cons j i < base := Fin.cases (Nat.mod_lt _ hpos) he i
    conv_lhs => rw [← hAddr]
    rw [coeff_radixPolynomial base hb _ hLine _ hDigits, flatPolynomialLine_coeff,
      polynomialLine_coeff_coeff]
    have hP := coeff_radixPolynomial base hb p hp e he
    have hR := coeff_radixPolynomial base hb r hr e he
    rw [hdec] at hP hR
    rw [hP, hR]
  · have hdiv : base ^ n ≤ index / base := by
      by_contra! h
      apply hindex
      rw [pow_succ]
      exact (Nat.div_lt_iff_lt_mul hpos).mp h
    have hp0 : (radixPolynomial base p).coeff (index / base) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_radixPolynomial_lt base hb p
        hp).trans_le hdiv)
    have hr0 : (radixPolynomial base r).coeff (index / base) = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt ((natDegree_radixPolynomial_lt base hb r
        hr).trans_le hdiv)
    have hl0 : (radixPolynomial base (flatPolynomialLine p r)).coeff index = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt
        ((natDegree_radixPolynomial_lt base hb _ hLine).trans_le (Nat.le_of_not_gt hindex))
    rw [hl0, hp0, hr0, sub_self]
    split <;> simp

end PolynomialSystems
