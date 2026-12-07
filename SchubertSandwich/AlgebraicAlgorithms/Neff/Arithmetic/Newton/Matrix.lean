
import SchubertSandwich.AlgebraicAlgorithms.Neff.Contours.ContourNewton
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! # A triangular determinant computation for Newton recovery -/

namespace PolynomialSystems

open Finset
open scoped Matrix BigOperators

variable {K : Type*} [Field K]

private theorem lowerNewtonPairs_sum_range (n : ℕ) (f : ℕ → ℕ → K) :
    (∑ p ∈ (lowerNewtonPairs n).attach, f p.val.1 p.val.2) =
      ∑ i ∈ range n, f i (n - i) := by
  rw [Finset.sum_attach (lowerNewtonPairs n) (fun p => f p.1 p.2)]
  refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
  · intro p hp
    exact Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  · intro a ha b hb h
    have h₁ := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1
    have h₂ := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hb).1
    exact Prod.ext h (by omega)
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    refine ⟨(i, n - i), Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by omega), hi'⟩, rfl⟩
  · intro p hp
    have he : p.2 = n - p.1 := by
      have h := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp hp).1
      omega
    rw [he]

private noncomputable def newtonStepWeight (moments : ℕ → K) (i j : ℕ) : K :=
  (-1) ^ (i + 1) * (-1) ^ j * moments (i - j) / i

private theorem newtonElementary_step_sum (moments : ℕ → K) (n : ℕ) :
    newtonElementary moments (n + 1) =
      ∑ j ∈ range (n + 1), newtonElementary moments j * newtonStepWeight moments (n + 1) j := by
  rw [newtonElementary,
    lowerNewtonPairs_sum_range (n + 1)
      (fun i j => (-1 : K) ^ i * newtonElementary moments i * moments j)]
  simp only [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  unfold newtonStepWeight
  rw [div_eq_mul_inv, Nat.cast_succ]
  ring

/-- The triangular Newton system has diagonal one and the Newton weights below the diagonal. -/
noncomputable def newtonCoefficientMatrix (moments : ℕ → K) (degree : ℕ) :
    Matrix (Fin (degree + 1)) (Fin (degree + 1)) K :=
  fun i j => (if i = j then 1 else 0) -
    (if j < i then newtonStepWeight moments i.val j.val else 0)


/-- Below the diagonal, the coefficient is the signed moment divided by the row number. -/
theorem newtonCoefficientMatrix_below (moments : ℕ → K) {degree : ℕ}
    {i j : Fin (degree + 1)} (h : j < i) :
    newtonCoefficientMatrix moments degree i j =
      (-1) ^ (i.val + j.val) * moments (i.val - j.val) / i.val := by
  simp only [newtonCoefficientMatrix, ite_eq_right (ne_of_gt h), ite_eq_left h, zero_sub,
    newtonStepWeight, pow_succ, pow_add]
  ring

/-- On and above the diagonal, the triangular Newton system agrees with the identity. -/
theorem newtonCoefficientMatrix_above (moments : ℕ → K) {degree : ℕ}
    {i j : Fin (degree + 1)} (h : i ≤ j) :
    newtonCoefficientMatrix moments degree i j = if i = j then 1 else 0 := by
  simp only [newtonCoefficientMatrix, ite_eq_right (not_lt.mpr h), sub_zero]

/-- Every Newton coefficient is computed by a determinant of a single
triangular system with one replaced column. -/
theorem newtonCoefficientMatrix_cramer (moments : ℕ → K) (degree : ℕ) :
    (newtonCoefficientMatrix moments degree).cramer (fun i => if i.val = 0 then 1 else 0) =
      fun i => newtonElementary moments i.val := by
  let M := newtonCoefficientMatrix moments degree
  let b : Fin (degree + 1) → K := fun i => if i.val = 0 then 1 else 0
  let e : Fin (degree + 1) → K := fun i => newtonElementary moments i.val
  have hdiag : M.IsLowerTriangular := by
    intro i j h
    change i < j at h
    simp [M, newtonCoefficientMatrix, ne_of_lt h, h.not_gt]
  have hdet : M.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular M hdiag]
    simp [M, newtonCoefficientMatrix]
  have hsol : M *ᵥ e = b := by
    funext i
    change (∑ j : Fin (degree + 1), M i j * e j) = b i
    simp only [M, newtonCoefficientMatrix, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul,
      zero_mul]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i)]
    have hsucc : (∑ j : Fin (degree + 1),
        if j < i then newtonStepWeight moments i.val j.val * e j else 0) =
        ∑ j ∈ range i.val, newtonElementary moments j * newtonStepWeight moments i.val j := by
      change (∑ j : Fin (degree + 1),
        if j.val < i.val then newtonStepWeight moments i.val j.val * newtonElementary moments
          j.val else 0) = _
      rw [Fin.sum_univ_eq_sum_range (fun j : ℕ =>
        if j < i.val then newtonStepWeight moments i.val j * newtonElementary moments j else 0),
        ← Finset.sum_filter]
      have hs : (range (degree + 1)).filter (· < i.val) = range i.val := by
        ext j
        simp only [mem_filter, mem_range]
        exact ⟨And.right, fun h => ⟨h.trans i.isLt, h⟩⟩
      rw [hs]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hsucc]
    by_cases hz : i.val = 0
    · have hi : i = 0 := Fin.ext hz
      subst i
      simp [e, b, newtonElementary]
    · have he := newtonElementary_step_sum moments (i.val - 1)
      have hi : i.val - 1 + 1 = i.val := by omega
      rw [hi] at he
      have hz' : i ≠ 0 := fun hi => hz (by subst i; rfl)
      simp [e, b, he, hz']
  change M.cramer b = e
  apply Matrix.mulVec_injective_of_det_ne_zero (show M.det ≠ 0 by rw [hdet]; exact one_ne_zero)
  rw [Matrix.mulVec_cramer, hdet, one_smul, hsol]

end PolynomialSystems
