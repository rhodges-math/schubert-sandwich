import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Determinants of products through fewer coordinates

A square matrix factoring through fewer coordinates has zero determinant
over every commutative ring. Multilinear expansion of the rows reduces this
to repeated inputs of the alternating determinant.

## Main results

* `Matrix.det_mul_eq_zero_of_card_lt` gives the rectangular factorization bound.
* `Matrix.det_masked_mul_eq_zero` gives its diagonal-mask form.
-/

namespace Matrix

universe u v w

variable {R : Type u} [CommRing R] {ι : Type v} {μ : Type w}
  [Fintype ι] [DecidableEq ι] [Fintype μ]

/-- A square matrix factoring through fewer coordinates has zero determinant. -/
theorem det_mul_eq_zero_of_card_lt (A : Matrix ι μ R) (B : Matrix μ ι R)
    (hcard : Fintype.card μ < Fintype.card ι) : (A * B).det = 0 := by
  have hrows : A * B = fun i => ∑ j : μ, A i j • B j := by
    ext i k
    simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change (detRowAlternating : (ι → R) [⋀^ι]→ₗ[R] R) (A * B) = 0
  rw [hrows]
  change (detRowAlternating : (ι → R) [⋀^ι]→ₗ[R] R).toMultilinearMap
    (fun i => ∑ j : μ, A i j • B j) = 0
  rw [MultilinearMap.map_sum]
  apply Finset.sum_eq_zero
  intro r _
  change (detRowAlternating : (ι → R) [⋀^ι]→ₗ[R] R)
    (fun i => A i (r i) • B (r i)) = 0
  rw [AlternatingMap.map_smul_univ]
  have hnoninj : ¬ Function.Injective (fun i => B (r i)) := by
    intro h
    apply Fintype.not_injective_of_card_lt r hcard
    intro i j hij
    exact h (congrArg B hij)
  rw [AlternatingMap.map_eq_zero_of_not_injective _ _ hnoninj, smul_zero]

variable [DecidableEq μ]

/-- A product masked to fewer middle coordinates has zero determinant. -/
theorem det_masked_mul_eq_zero (A : Matrix ι μ R) (B : Matrix μ ι R) (S : Finset μ)
    (hcard : S.card < Fintype.card ι) :
    (A * diagonal (fun j => if j ∈ S then (1 : R) else 0) * B).det = 0 := by
  have hfactor : A * diagonal (fun j => if j ∈ S then (1 : R) else 0) * B =
      A.submatrix id (Subtype.val : S → μ) * B.submatrix Subtype.val id := by
    ext i j
    change (∑ s : μ, (A * diagonal (fun k => if k ∈ S then (1 : R) else 0)) i s * B s j) =
      ∑ s : S, A i s.val * B s.val j
    calc
      _ = ∑ s : μ, if s ∈ S then A i s * B s j else 0 := by
        simp only [Matrix.mul_diagonal, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
      _ = ∑ s ∈ S, A i s * B s j := by
        rw [← Finset.sum_filter]
        simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = _ := (Finset.sum_coe_sort S (fun s => A i s * B s j)).symm
  rw [hfactor]
  apply det_mul_eq_zero_of_card_lt
  simpa only [Fintype.card_coe] using hcard

end Matrix
