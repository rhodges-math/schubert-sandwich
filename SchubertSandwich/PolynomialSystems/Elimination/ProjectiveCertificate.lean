import SchubertSandwich.PolynomialSystems.Elimination.HomogeneousEvaluation

/-! # Polynomial certificates for generic absence of projective zeros -/

namespace PolynomialSystems

open MvPolynomial Matrix

variable {K σ : Type*} [Field K]

/-- Evaluate the parameter in a polynomial system whose coefficients are univariate polynomials. -/
noncomputable def specializePolynomial (t : K) (p : MvPolynomial σ (Polynomial K)) :
    MvPolynomial σ K := map (Polynomial.evalRingHom t) p

/-- Specializing a constant coefficient family returns its original polynomial. -/
theorem specializePolynomial_const (t : K) (p : MvPolynomial σ K) :
    specializePolynomial t (map Polynomial.C p) = p := by
  have h : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by
    ext x
    simp
  rw [specializePolynomial, MvPolynomial.map_map, h, MvPolynomial.map_id]

private theorem pure_evaluation_nonzero (x : σ → K) (j : σ) (hj : x j ≠ 0) (M : ℕ) :
    aeval x (monomial (Finsupp.single j M) (1 : K)) ≠ 0 := by
  rw [← X_pow_eq_monomial, map_pow, aeval_X]
  exact pow_ne_zero _ hj

/-- A polynomial family whose specialization at `base` has only the origin as a possible
common zero acquires a nonzero common zero only at roots of a single nonzero polynomial. -/
theorem exists_projective_exception_polynomial {ι : Type*} [IsAlgClosed K] [Fintype σ] [Fintype ι]
    (F : ι → MvPolynomial σ (Polynomial K))
    (d : ι → ℕ) (hF : ∀ t i, (specializePolynomial t (F i)).IsHomogeneous (d i)) (base : K)
    (hbase : MvPolynomial.zeroLocus K
      (Ideal.span (Set.range (fun i => specializePolynomial base (F i)))) ⊆ ({0} : Set (σ → K))) :
    ∃ q : Polynomial K, q.eval base = 1 ∧ ∀ t, q.eval t ≠ 0 →
      ∀ x : σ → K, (∀ i, aeval x (specializePolynomial t (F i)) = 0) → x = 0 := by
  classical
  obtain ⟨M, hd, hM⟩ := exists_projective_certificate_degree
    (fun i => specializePolynomial base (F i)) d (hF base) hbase
  let E := HomogeneousExponent σ M
  choose c hcdeg hc using fun e : E => hM e.val e.property
  let r : E → MvPolynomial σ (Polynomial K) := fun e => ∑ i, map Polynomial.C (c e i) * F i
  let A : Matrix E E (Polynomial K) := Matrix.of fun row col => (r col).coeff row.val
  let evalA (t : K) : Matrix E E K := A.map (Polynomial.evalRingHom t)
  have heav (t : K) (e : E) :
      specializePolynomial t (r e) = ∑ i, c e i * specializePolynomial t (F i) := by
    change map (Polynomial.evalRingHom t) (∑ i, map Polynomial.C (c e i) * F i) = _
    simp only [map_sum, map_mul]
    exact Finset.sum_congr rfl fun i _ => by
      change specializePolynomial t (map Polynomial.C (c e i)) *
        specializePolynomial t (F i) = _
      rw [specializePolynomial_const]
  have hentry (t : K) (row col : E) : (evalA t) row col =
      (specializePolynomial t (r col)).coeff row.val := by
    simp [evalA, A, specializePolynomial, coeff_map]
  have hdet (t : K) : A.det.eval t = (evalA t).det :=
    RingHom.map_det (Polynomial.evalRingHom t) A
  refine ⟨A.det, ?_, fun t ht x hx => ?_⟩
  · have hdiag : evalA base = 1 := by
      ext row col
      rw [hentry, heav, hc]
      by_cases h : row = col
      · subst col
        simp
      · have hne : col.val ≠ row.val := fun he => h (Subtype.ext he.symm)
        simp [coeff_monomial, h, hne]
    rw [hdet, hdiag, Matrix.det_one]
  · by_contra hne
    have hsome : ∃ i, x i ≠ 0 := by
      by_contra! hall
      exact hne (funext hall)
    obtain ⟨i, hi⟩ := hsome
    let e₀ : E := ⟨Finsupp.single i M, Finsupp.degree_single _ _⟩
    let v : E → K := fun e => aeval x (monomial e.val (1 : K))
    have hv₀ : v e₀ ≠ 0 := by
      change aeval x (monomial (Finsupp.single i M) (1 : K)) ≠ 0
      exact pure_evaluation_nonzero x i hi M
    have hm : (evalA t).transpose *ᵥ v = 0 := by
      funext col
      change (∑ row : E, evalA t row col * v row) = 0
      have hr : (specializePolynomial t (r col)).IsHomogeneous M := by
        rw [heav]
        apply IsHomogeneous.sum
        intro j _
        simpa only [Nat.sub_add_cancel (hd j)] using (hcdeg col j).mul (hF t j)
      simp_rw [hentry]
      change (∑ row : E, (specializePolynomial t (r col)).coeff row.val *
        aeval x (monomial row.val (1 : K))) = 0
      rw [eval_sum_homogeneous_monomials hr, heav]
      simp only [map_sum, map_mul, hx, mul_zero, Finset.sum_const_zero]
    have hz := Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hm (i := e₀)
      (mem_nonZeroDivisors_of_ne_zero hv₀)
    rw [Matrix.det_transpose] at hz
    exact ht (hdet t ▸ hz)

end PolynomialSystems
