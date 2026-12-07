import Mathlib.RingTheory.Polynomial.DegreeLT
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Polynomial.FieldDivision

/-! # A triangular coefficient system for polynomial division -/

namespace PolynomialSystems

open Polynomial
open scoped Matrix

variable {K : Type*} [Field K]

/-- The possible quotient coefficients for a dividend at least as large as its divisor. -/
abbrev polynomialQuotientWidth (p q : Polynomial K) : ℕ := p.natDegree - q.natDegree + 1

private noncomputable def polynomialQuotientMap (q : Polynomial K) (width : ℕ) :
    degreeLT K width →ₗ[K] (Fin width → K) where
  toFun w i := ((w : Polynomial K) * q).coeff (q.natDegree + i.val)
  map_add' x y := by
    funext i
    simp only [Submodule.coe_add, add_mul, coeff_add, Pi.add_apply]
  map_smul' k x := by
    funext i
    simp only [RingHom.id_apply, Submodule.coe_smul, smul_mul_assoc, coeff_smul, Pi.smul_apply]

/-- Select the rows at and above the divisor degree in multiplication by the divisor. -/
noncomputable def polynomialQuotientMatrix (q : Polynomial K) (width : ℕ) :
    Matrix (Fin width) (Fin width) K :=
  LinearMap.toMatrix (degreeLT.basis K width) (Pi.basisFun K (Fin width))
    (polynomialQuotientMap q width)

/-- The top-coefficient multiplication matrix consists of shifts of the divisor coefficients. -/
theorem polynomialQuotientMatrix_apply (q : Polynomial K) (width : ℕ) (i j : Fin width) :
    polynomialQuotientMatrix q width i j =
      if j.val ≤ q.natDegree + i.val then q.coeff (q.natDegree + i.val - j.val) else 0 := by
  rw [polynomialQuotientMatrix, LinearMap.toMatrix_apply]
  change ((degreeLT.basis K width j : Polynomial K) * q).coeff _ = _
  rw [degreeLT.basis_val, coeff_X_pow_mul']

/-- The quotient coefficient matrix is upper triangular with a constant diagonal. -/
theorem polynomialQuotientMatrix_det (q : Polynomial K) (width : ℕ) :
    (polynomialQuotientMatrix q width).det = q.leadingCoeff ^ width := by
  have h : (polynomialQuotientMatrix q width).IsUpperTriangular := by
    intro i j hij
    change j.val < i.val at hij
    rw [polynomialQuotientMatrix_apply, ite_eq_left (by omega)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)
  rw [Matrix.det_of_isUpperTriangular h]
  simp only [polynomialQuotientMatrix_apply, Nat.le_add_left, ite_true,
    Nat.add_sub_cancel_right, coeff_natDegree, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]

/-- If the dividend degree dominates the divisor degree, the quotient has exactly
the expected degree. -/
theorem polynomialQuotient_natDegree {p q : Polynomial K} (hp : p ≠ 0) (hq : q ≠ 0)
    (hdeg : q.natDegree ≤ p.natDegree) : (p / q).natDegree = p.natDegree - q.natDegree := by
  have hle : q.degree ≤ p.degree := by
    rw [degree_eq_natDegree hp, degree_eq_natDegree hq]
    exact WithBot.coe_le_coe.mpr hdeg
  have hr : p / q ≠ 0 := fun hz => (not_lt_of_ge hle) ((Polynomial.div_eq_zero_iff hq).mp hz)
  have he := degree_add_div hq hle
  rw [degree_eq_natDegree hp, degree_eq_natDegree hq, degree_eq_natDegree hr] at he
  have he' : q.natDegree + (p / q).natDegree = p.natDegree := WithBot.coe_eq_coe.mp he
  omega

/-- The quotient solves the top-coefficient multiplication equations. -/
theorem polynomialQuotientMatrix_mulVec_eq {p q : Polynomial K} (hp : p ≠ 0) (hq : q ≠ 0)
    (hdeg : q.natDegree ≤ p.natDegree) :
    polynomialQuotientMatrix q (polynomialQuotientWidth p q) *ᵥ (fun i => (p / q).coeff i.val) =
      fun i => p.coeff (q.natDegree + i.val) := by
  let width := polynomialQuotientWidth p q
  have hbound : (p / q).degree < (width : ℕ) := by
    have hn : p / q ≠ 0 := by
      intro hz
      have hlt := (Polynomial.div_eq_zero_iff hq).mp hz
      exact (not_lt_of_ge hdeg) (natDegree_lt_natDegree hp hlt)
    apply (natDegree_lt_iff_degree_lt hn).mp
    rw [polynomialQuotient_natDegree hp hq hdeg]
    exact Nat.lt_succ_self _
  let w : degreeLT K width := ⟨p / q, mem_degreeLT.mpr hbound⟩
  have hrepr : (fun i : Fin width => (p / q).coeff i.val) = (degreeLT.basis K width).repr w := rfl
  rw [hrepr, polynomialQuotientMatrix, LinearMap.toMatrix_mulVec_repr]
  funext i
  change ((p / q) * q).coeff (q.natDegree + i.val) = p.coeff (q.natDegree + i.val)
  have hdiv : (p / q) * q + p % q = p := by
    simpa only [mul_comm q (p / q)] using EuclideanDomain.div_add_mod p q
  have hzero : (p % q).coeff (q.natDegree + i.val) = 0 := by
    apply coeff_eq_zero_of_degree_lt
    exact (degree_mod_lt _ hq).trans_le ((degree_eq_natDegree hq).trans_le
      (WithBot.coe_le_coe.mpr (Nat.le_add_right _ _)))
  have h := congrArg (fun f : Polynomial K => f.coeff (q.natDegree + i.val)) hdiv
  simpa only [coeff_add, hzero, add_zero] using h

/-- Cramer's rule recovers all quotient coefficients through parallel
determinant evaluations of the triangular coefficient system. -/
theorem polynomialQuotientMatrix_cramer {p q : Polynomial K} (hp : p ≠ 0) (hq : q ≠ 0)
    (hdeg : q.natDegree ≤ p.natDegree) :
    let M := polynomialQuotientMatrix q (polynomialQuotientWidth p q)
    M.det⁻¹ • M.cramer (fun i => p.coeff (q.natDegree + i.val)) =
      fun i => (p / q).coeff i.val := by
  let M := polynomialQuotientMatrix q (polynomialQuotientWidth p q)
  let b : Fin (polynomialQuotientWidth p q) → K := fun i => p.coeff (q.natDegree + i.val)
  have hdet : M.det ≠ 0 := by
    change (polynomialQuotientMatrix q (polynomialQuotientWidth p q)).det ≠ 0
    rw [polynomialQuotientMatrix_det]
    exact pow_ne_zero _ (leadingCoeff_ne_zero.mpr hq)
  change M.det⁻¹ • M.cramer b = _
  apply Matrix.mulVec_injective_of_det_ne_zero hdet
  rw [Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hdet, one_smul]
  exact (polynomialQuotientMatrix_mulVec_eq hp hq hdeg).symm

end PolynomialSystems
