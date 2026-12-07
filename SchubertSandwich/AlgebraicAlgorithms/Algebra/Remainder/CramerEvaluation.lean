import SchubertSandwich.AlgebraicAlgorithms.Algebra.Remainder.Matrix

/-! # Evaluate a monic remainder row directly from its Cramer numerators -/

namespace PolynomialSystems

open Polynomial Finset
open scoped Polynomial BigOperators

variable {K : Type*} [Field K]

private noncomputable def remainderValueMap (p q : K[X]) (degree : ℕ) (x : K) :
    (degreeLT K (q.natDegree - degree) × degreeLT K (p.natDegree - degree)) →ₗ[K] K where
  toFun u := (u.1 : K[X]).eval x * p.eval x + (u.2 : K[X]).eval x * q.eval x
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, eval_add]
    ring
  map_smul' a u := by
    simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, eval_smul, smul_eq_mul,
      RingHom.id_apply]
    ring

/-- Each summand multiplies a Cramer numerator by the evaluation of the
corresponding shifted original polynomial. -/
theorem remainderMonicPolynomial_eval_eq_cramer (p q : K[X]) (degree : ℕ) (x : K) :
    let M := remainderSylvesterMatrix p q degree
    let b := fun i : Fin (remainderCoefficientCount p q degree) => if i.val = 0 then 1 else 0
    (remainderMonicPolynomial p q degree).eval x =
      M.det⁻¹ * ∑ i : Fin (remainderCoefficientCount p q degree), M.cramer b i *
        (if i.val < q.natDegree - degree then x ^ i.val * p.eval x
          else x ^ (i.val - (q.natDegree - degree)) * q.eval x) := by
  classical
  intro M b
  let d₁ := q.natDegree - degree
  let d₂ := p.natDegree - degree
  let B := degreeLT.basisProd K d₁ d₂
  let L := remainderValueMap p q degree x
  have h : (remainderMonicPolynomial p q degree).eval x =
      L (B.equivFun.symm (M.det⁻¹ • M.cramer b)) := by
    unfold remainderMonicPolynomial
    rw [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_mul]
    rfl
  rw [h, Module.Basis.equivFun_symm_apply, map_sum, mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc]
  congr 1
  induction i using Fin.addCases with
  | left i =>
    congr 1
    change L (B (i.castAdd d₂)) = _
    simp only [B, degreeLT.basisProd_castAdd, L, remainderValueMap, LinearMap.coe_mk,
      AddHom.coe_mk, degreeLT.basis_val, ZeroMemClass.coe_zero, eval_X_pow, eval_zero,
      zero_mul, add_zero, Fin.val_castAdd]
    rw [ite_eq_left (show i.val < q.natDegree - degree from i.isLt)]
  | right i =>
    congr 1
    change L (B (i.natAdd d₁)) = _
    have h : ¬ d₁ + i.val < q.natDegree - degree := by change ¬ d₁ + i.val < d₁; omega
    simp only [B, degreeLT.basisProd_natAdd, L, remainderValueMap, LinearMap.coe_mk, AddHom.coe_mk,
      degreeLT.basis_val, ZeroMemClass.coe_zero, eval_X_pow, eval_zero, zero_mul, zero_add,
      Fin.val_natAdd]
    rw [ite_eq_right h, show d₁ + i.val - (q.natDegree - degree) = i.val from
      Nat.add_sub_cancel_left _ _]

end PolynomialSystems
