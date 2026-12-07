import SchubertSandwich.PolynomialSystems.Elimination.SeparatingProjection
import SchubertSandwich.PolynomialSystems.Elimination.ResultantProjectedRoots

/-! # Exact resultant roots and coordinate recovery for an eligible projection -/

namespace PolynomialSystems

open MvPolynomial

variable {K : Type*} [Field K] {n D : ℕ}

private theorem projected_eval_of_affine {v : Option (Fin n) → K} (hv : v none ≠ 0)
    (u : Fin n → K) (t : K) :
    (projectToUnivariate u (projectiveLinear v)).eval t =
      v none * (t + ∑ j, affineCoordinates v j * u j) := by
  rw [projectToUnivariate_linear, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_C, mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [← mul_assoc]
  congr 1
  unfold affineCoordinates
  rw [mul_comm, div_mul_cancel₀ _ hv]

/-- A direction avoiding every factor at infinity gives a nonzero projected
polynomial, and its roots are exactly the finite projections. -/
theorem projected_product_roots (v : Fin D → Option (Fin n) → K) (u : Fin n → K)
    {s : K} (hs : s ≠ 0) (hinfinity : ∀ i, v i none = 0 → (∑ j, v i (some j) * u j) ≠ 0) :
    let R := C s * ∏ i, projectiveLinear (v i)
    projectToUnivariate u R ≠ 0 ∧ ∀ t,
      (projectToUnivariate u R).IsRoot t ↔
        ∃ i, v i none ≠ 0 ∧ t = -(∑ j, affineCoordinates (v i) j * u j) := by
  classical
  let R := C s * ∏ i, projectiveLinear (v i)
  have hC : projectToUnivariate u (C s) = Polynomial.C s := (projectToUnivariate u).commutes s
  have hprod : projectToUnivariate u R = Polynomial.C s * ∏ i,
      projectToUnivariate u (projectiveLinear (v i)) := by
    change projectToUnivariate u (C s * ∏ i, projectiveLinear (v i)) = _
    rw [map_mul, hC, map_prod]
  change projectToUnivariate u R ≠ 0 ∧ _
  constructor
  · rw [hprod]
    refine mul_ne_zero (Polynomial.C_ne_zero.mpr hs) (Finset.prod_ne_zero_iff.mpr fun i _ => ?_)
    rw [projectToUnivariate_linear]
    by_cases hi : v i none = 0
    · simpa only [hi, map_zero, zero_mul, zero_add, ne_eq, Polynomial.C_eq_zero]
        using (hinfinity i hi)
    · intro he
      apply hi
      have hn := congrArg (fun p : Polynomial K => p.coeff 1) he
      simpa using hn
  · intro t
    change (projectToUnivariate u R).eval t = 0 ↔ _
    rw [hprod, Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero, or_iff_right hs,
      Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨i, _, hi⟩
      have hn : v i none ≠ 0 := by
        intro he
        rw [projectToUnivariate_linear, he, map_zero, zero_mul, zero_add, Polynomial.eval_C] at hi
        exact hinfinity i he hi
      rw [projected_eval_of_affine hn, mul_eq_zero, or_iff_right hn] at hi
      exact ⟨i, hn, eq_neg_of_add_eq_zero_left hi⟩
    · rintro ⟨i, hi, ht⟩
      exact ⟨i, Finset.mem_univ _, by rw [projected_eval_of_affine hi, ht, neg_add_cancel,
        mul_zero]⟩

variable [CharZero K]

/-- A single direction in the bounded list recovers every finite factor's coordinates
through the first nonzero Taylor coefficient of the projected polynomial. -/
theorem exists_projected_product_recovery (v : Fin D → Option (Fin n) → K) (hv : ∀ i, v i ≠ 0)
    (s : K) (hs : s ≠ 0) :
    let R := C s * ∏ i, projectiveLinear (v i)
    ∃ a ≤ n * D ^ 2,
      let u := momentDirection (K := K) a
      projectToUnivariate u R ≠ 0 ∧
      ∀ i, v i none ≠ 0 → ∃ t : K, (projectToUnivariate u R).IsRoot t ∧
        t = -(∑ j, affineCoordinates (v i) j * u j) ∧ ∃ m < D,
        (∀ j < m + 1, (Polynomial.taylor t (projectToUnivariate u R)).coeff j = 0) ∧
        (Polynomial.taylor t (projectToUnivariate u R)).coeff (m + 1) ≠ 0 ∧
        ∀ j, (Polynomial.taylor t (projectToUnivariate u (pderiv (some j) R))).coeff m /
          ((↑(m + 1) : K) * (Polynomial.taylor t (projectToUnivariate u R)).coeff (m + 1)) =
          affineCoordinates (v i) j := by
  obtain ⟨a, ha, hinfty, hsep⟩ := exists_separating_momentDirection v hv
  let u : Fin n → K := momentDirection a
  let R := C s * ∏ i, projectiveLinear (v i)
  have hroots := projected_product_roots v u hs hinfty
  refine ⟨a, ha, hroots.1, fun i hi => ?_⟩
  let x := affineCoordinates (v i)
  let t := -(∑ j, x j * u j)
  have hroot : (projectToUnivariate u R).IsRoot t := (hroots.2 t).mpr ⟨i, hi, rfl⟩
  have hvanish : (projectToUnivariate u (projectiveLinear (v i))).eval t = 0 := by
    rw [projected_eval_of_affine hi]
    change v i none * (t + ∑ j, x j * u j) = 0
    rw [neg_add_cancel, mul_zero]
  refine ⟨t, hroot, rfl, ?_⟩
  have hmatch (k : Fin D) (hk : (projectToUnivariate u (projectiveLinear (v k))).eval t = 0) :
      v k none ≠ 0 ∧ ∀ j, v k (some j) / v k none = x j := by
    have hn : v k none ≠ 0 := by
      intro he
      rw [projectToUnivariate_linear, he, map_zero, zero_mul, zero_add, Polynomial.eval_C] at hk
      exact hinfty k he hk
    rw [projected_eval_of_affine hn, mul_eq_zero, or_iff_right hn] at hk
    have htx : t = -(∑ j, affineCoordinates (v k) j * u j) := eq_neg_of_add_eq_zero_left hk
    have hb : (∑ j, affineCoordinates (v k) j * u j) = ∑ j, affineCoordinates (v i) j * u j :=
      neg_injective htx.symm
    exact ⟨hn, congrFun (hsep k i hn hi hb)⟩
  simpa only [Fintype.card_fin] using projected_resultant_coordinates u x t rfl v s hs ⟨i,
    hvanish⟩ hmatch

end PolynomialSystems
