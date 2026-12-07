import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Matrix.Mul

/-! # The rank of square Cauchy matrices

A linear combination of Cauchy columns gives a polynomial after
multiplying by the common denominator. Evaluating at the poles recovers
each coefficient of the linear combination.
-/

namespace PolynomialSystems

open Finset Matrix Polynomial

variable {K : Type*} [Field K] {n : ℕ}

/-- A square Cauchy matrix with distinct row and column parameters and
nonvanishing denominators has trivial kernel. The same statement applies
to every square submatrix. -/
theorem eq_zero_of_cauchy_mulVec_eq_zero (a b c : Fin n → K)
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hden : ∀ i j, a i + b j ≠ 0)
    (hzero : (Matrix.of (fun i j => (a i + b j)⁻¹)).mulVec c = 0) :
    c = 0 := by
  classical
  let d (j : Fin n) : Polynomial K := X + C (b j)
  let p := ∑ j : Fin n, C (c j) * ∏ k ∈ (univ : Finset (Fin n)).erase j, d k
  have hd (j : Fin n) (x : K) : (d j).eval x = x + b j := by simp [d]
  have hcap : p.natDegree ≤ n - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro j _
    refine (natDegree_C_mul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
    calc
      _ ≤ ∑ _k ∈ (univ : Finset (Fin n)).erase j, 1 := by
        apply sum_le_sum
        intro i _
        exact (natDegree_add_le _ _).trans (by simp)
      _ = n - 1 := by simp
  have hrow (i : Fin n) : (∑ j, (a i + b j)⁻¹ * c j) = 0 := by
    simpa [Matrix.mulVec, dotProduct] using congrFun hzero i
  have hp_eval (i : Fin n) : p.eval (a i) = 0 := by
    simp only [p, eval_finsetSum, eval_mul, eval_C, eval_prod, hd]
    have heq :
        (∑ j : Fin n, c j * ∏ k ∈ (univ : Finset (Fin n)).erase j, (a i + b k)) =
          (∏ k : Fin n, (a i + b k)) * ∑ j : Fin n, (a i + b j)⁻¹ * c j := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      rw [← prod_erase_mul _ _ hj]
      calc
        _ = (∏ k ∈ (univ : Finset (Fin n)).erase j, (a i + b k)) *
            ((a i + b j) * (a i + b j)⁻¹) * c j := by
          rw [mul_inv_cancel₀ (hden i j), mul_one, mul_comm]
        _ = _ := by ring
    rw [heq, hrow, mul_zero]
  funext j
  have hp : p = 0 := by
    by_contra hp'
    let toRoot (i : Fin n) : p.roots.toFinset :=
      ⟨a i, Multiset.mem_toFinset.mpr ((mem_roots hp').mpr (hp_eval i))⟩
    have hinj : Function.Injective toRoot := by
      intro i k h
      apply ha
      exact congrArg (fun r : p.roots.toFinset => r.val) h
    have hl := Fintype.card_le_of_injective toRoot hinj
    rw [Fintype.card_fin, Fintype.card_coe] at hl
    have hr := (Multiset.toFinset_card_le p.roots).trans (card_roots' p)
    have hj : 0 < n := Nat.zero_lt_of_lt j.isLt
    omega
  have hev : p.eval (-b j) = c j * ∏ k ∈ (univ : Finset (Fin n)).erase j, (-b j + b k) := by
    simp only [p, eval_finsetSum, eval_mul, eval_C, eval_prod, hd]
    apply sum_eq_single j
    · intro i _ hij
      have hm : j ∈ (univ : Finset (Fin n)).erase i := mem_erase.mpr ⟨hij.symm, mem_univ _⟩
      rw [prod_eq_zero hm (neg_add_cancel _), mul_zero]
    · simp
  rw [hp, eval_zero] at hev
  have hprod : (∏ k ∈ (univ : Finset (Fin n)).erase j, (-b j + b k)) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro k hk
    rw [neg_add_eq_sub, sub_ne_zero]
    exact fun h => (mem_erase.mp hk).1 (hb h)
  exact (mul_eq_zero.mp hev.symm).resolve_right hprod

end PolynomialSystems
