import SchubertSandwich.PolynomialSystems.Elimination.ResultantColumns
import SchubertSandwich.PolynomialSystems.Elimination.TruncatedMonomials
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # The affine resultant matrix and its vanishing at a common zero -/

namespace PolynomialSystems

open MvPolynomial Matrix

variable {K : Type*} [CommRing K] {n : ℕ}

/-- Coefficients of all column polynomials in the total-degree monomial basis. -/
noncomputable def affineResultantMatrix (f : Fin n → MvPolynomial (Fin n) K) (d : ℕ)
    (u : Option (Fin n) → K) :
    Matrix (TruncatedExponent (Fin n) (affineResultantDegree n d))
      (TruncatedExponent (Fin n) (affineResultantDegree n d)) K :=
  Matrix.of fun row col => (affineResultantColumn f d u col).coeff row.val

/-- The determinant of the degree-truncated coefficient matrix. -/
noncomputable def affineResultant (f : Fin n → MvPolynomial (Fin n) K) (d : ℕ)
    (u : Option (Fin n) → K) : K := (affineResultantMatrix f d u).det

/-- The diagonal specialization of the determinant is one. -/
theorem affineResultant_diagonal (d : ℕ) :
    affineResultant (fun i => (X i : MvPolynomial (Fin n) K) ^ d) d
        (fun j => if j = none then 1 else 0) = 1 := by
  classical
  have hdiag : affineResultantMatrix (K := K) (fun i : Fin n => X i ^ d) d
      (fun j => if j = none then 1 else 0) = 1 := by
    ext row col
    rw [affineResultantMatrix, Matrix.of_apply, affineResultantColumn_diagonal]
    by_cases h : row = col
    · subst col
      simp
    · have hn : row.val ≠ col.val := fun he => h (Subtype.ext he)
      simp [coeff_monomial, h, Ne.symm hn]
  rw [affineResultant, hdiag, Matrix.det_one]

/-- Evaluation at a common zero annihilates every column, giving a zero determinant. -/
theorem affineResultant_zero_of_common_root (f : Fin n → MvPolynomial (Fin n) K) (d : ℕ)
    (hdeg : ∀ i, (f i).totalDegree ≤ d) (u : Option (Fin n) → K) (x : Fin n → K)
    (hf : ∀ i, aeval x (f i) = 0) (hu : aeval x (resultantLinear u) = 0) :
    affineResultant f d u = 0 := by
  classical
  let I := TruncatedExponent (Fin n) (affineResultantDegree n d)
  let v : I → K := fun e => aeval x (monomial e.val 1)
  let zero : I := ⟨0, by simp⟩
  have hmul : (affineResultantMatrix f d u).transpose *ᵥ v = 0 := by
    funext col
    change (∑ e : I, (affineResultantColumn f d u col).coeff e.val * v e) = 0
    rw [eval_sum_truncated_monomial _ (affineResultantColumn_degree_le f d hdeg u col)]
    exact aeval_affineResultantColumn_eq_zero f d u x hf hu col
  have hval : v zero = 1 := by simp [v, zero]
  have hdet := Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hmul
    (i := zero) (by rw [hval]; exact one_mem _)
  simpa only [Matrix.det_transpose, affineResultant] using hdet

/-- A coefficient homomorphism commutes with the resultant determinant. -/
theorem map_affineResultant {L : Type*} [CommRing L] (g : K →+* L)
    (f : Fin n → MvPolynomial (Fin n) K) (d : ℕ) (u : Option (Fin n) → K) :
    g (affineResultant f d u) = affineResultant (fun i => MvPolynomial.map g (f i)) d
      (fun i => g (u i)) := by
  classical
  unfold affineResultant
  rw [RingHom.map_det]
  congr 1
  ext row col
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, affineResultantMatrix, Matrix.of_apply,
    ← coeff_map, map_affineResultantColumn]

end PolynomialSystems
