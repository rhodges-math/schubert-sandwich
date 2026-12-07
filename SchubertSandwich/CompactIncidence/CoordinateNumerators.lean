import SchubertSandwich.CompactIncidence.PolynomialComponents
import SchubertSandwich.CompactIncidence.PolynomialAdjoint
import SchubertSandwich.CompactIncidence.TargetCoordinates

/-! # Real polynomial target-coordinate numerators

The imaginary Hermitian projection and the prescribed real coordinate recording are
linear in matrix entries and conjugates. Their polynomial numerators preserve degree.
-/

namespace CompactIncidence

open MvPolynomial Matrix
open scoped Classical

variable {σ : Type*} {n : ℕ}

/-- The polynomial numerator of the imaginary Hermitian part. -/
noncomputable def imaginaryPolynomial (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℂ)) :
    Matrix (Fin n) (Fin n) (MvPolynomial σ ℂ) :=
  (C ((2 * Complex.I)⁻¹) : MvPolynomial σ ℂ) • (A - polynomialAdjoint A)

/-- Record the prescribed Hermitian entries as real-coefficient polynomials. -/
noncomputable def coordinatePolynomials (H : Matrix (Fin n) (Fin n) (MvPolynomial σ ℂ)) :
    Matrix (Fin n) (Fin n) (MvPolynomial σ ℝ) := fun i j =>
  if i = j then realPartPolynomial (H i i) else
    if j < i then realPartPolynomial (H i j) else realPartPolynomial (C (-Complex.I) * H j i)

/-- The pole-free coordinate polynomials of a pair of complex numerator matrices. -/
noncomputable def targetPolynomials
    (G : Matrix (Fin n) (Fin n) (MvPolynomial σ ℂ) ×
      Matrix (Fin n) (Fin n) (MvPolynomial σ ℂ)) : Fin (2 * (n * n)) → MvPolynomial σ ℝ :=
  fun a =>
    let p := (targetIndexEquiv n).symm a
    coordinatePolynomials (imaginaryPolynomial (if p.1 = 0 then G.1 else G.2)) p.2.1 p.2.2

/-- Imaginary Hermitian projection cannot increase a uniform polynomial degree budget. -/
theorem imaginaryPolynomial_totalDegree (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℂ))
    (d : ℕ) (hA : ∀ i j, (A i j).totalDegree ≤ d) (i j : Fin n) :
    (imaginaryPolynomial A i j).totalDegree ≤ d := by
  have hdiff : ∀ i j, ((A - polynomialAdjoint A) i j).totalDegree ≤ d := by
    intro i j
    exact (polynomial_totalDegree_sub _ _).trans
      (max_le (hA i j) (polynomialAdjoint_totalDegree A d hA i j))
  have hscale := matrix_totalDegree_smul (p := (C ((2 * Complex.I)⁻¹) : MvPolynomial σ ℂ))
    (a := 0) (b := d) (by simp only [totalDegree_C, le_refl]) hdiff i j
  simpa only [imaginaryPolynomial, zero_add] using hscale

/-- Real coordinate recording cannot increase the entry-degree budget. -/
theorem coordinatePolynomials_totalDegree (H : Matrix (Fin n) (Fin n) (MvPolynomial σ ℂ))
    (d : ℕ) (hH : ∀ i j, (H i j).totalDegree ≤ d) (i j : Fin n) :
    (coordinatePolynomials H i j).totalDegree ≤ d := by
  unfold coordinatePolynomials
  split_ifs
  · exact (totalDegree_realPartPolynomial _).trans (hH i i)
  · exact (totalDegree_realPartPolynomial _).trans (hH i j)
  · apply (totalDegree_realPartPolynomial _).trans
    exact (totalDegree_mul _ _).trans (by simpa only [totalDegree_C, zero_add] using hH j i)

/-- The target coordinate numerators preserve the original matrix-entry degree budget. -/
theorem targetPolynomials_totalDegree
    (G : Matrix (Fin n) (Fin n) (MvPolynomial σ ℂ) ×
      Matrix (Fin n) (Fin n) (MvPolynomial σ ℂ)) (d : ℕ)
    (hG : ∀ i j, (G.1 i j).totalDegree ≤ d ∧ (G.2 i j).totalDegree ≤ d)
    (a : Fin (2 * (n * n))) : (targetPolynomials G a).totalDegree ≤ d := by
  unfold targetPolynomials
  apply coordinatePolynomials_totalDegree
  intro i j
  apply imaginaryPolynomial_totalDegree
  intro r s
  split_ifs
  · exact (hG r s).1
  · exact (hG r s).2

/-- Imaginary polynomial projection evaluates to the pole-free Hermitian projection. -/
theorem aeval_imaginaryPolynomial (A : Matrix (Fin n) (Fin n) (MvPolynomial σ ℂ))
    (x : σ → ℝ) :
    (imaginaryPolynomial A).map (aeval (fun i => (x i : ℂ))) =
      imaginaryHermitian (A.map (aeval (fun i => (x i : ℂ)))) := by
  ext i j
  simp only [imaginaryPolynomial, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
    map_mul, aeval_C, map_sub, Matrix.sub_apply, polynomialAdjoint, Matrix.transpose_apply,
    aeval_conjugatePolynomial, imaginaryHermitian]
  rw [div_eq_mul_inv]
  exact mul_comm _ _

/-- Real coordinate recording agrees with evaluation of its real numerator polynomials. -/
theorem aeval_coordinatePolynomials (H : Matrix (Fin n) (Fin n) (MvPolynomial σ ℂ))
    (x : σ → ℝ) :
    (coordinatePolynomials H).map (aeval x) =
      hermitianCoords (H.map (aeval (fun i => (x i : ℂ)))) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [coordinatePolynomials, Matrix.map_apply, ite_true, aeval_realPartPolynomial,
      hermitianCoords]
  · by_cases hji : j < i
    · simp only [coordinatePolynomials, Matrix.map_apply, hij, hji, ite_false, ite_true,
        aeval_realPartPolynomial, hermitianCoords]
    · simp only [coordinatePolynomials, Matrix.map_apply, hij, hji, ite_false,
        aeval_realPartPolynomial, hermitianCoords, map_mul, aeval_C]
      simp

/-- Evaluating the target polynomial family gives the original target-coordinate map. -/
theorem aeval_targetPolynomials
    (G : Matrix (Fin n) (Fin n) (MvPolynomial σ ℂ) ×
      Matrix (Fin n) (Fin n) (MvPolynomial σ ℂ)) (x : σ → ℝ) :
    (fun a => aeval x (targetPolynomials G a)) =
      targetCoords (G.1.map (aeval (fun i => (x i : ℂ))),
        G.2.map (aeval (fun i => (x i : ℂ)))) := by
  funext a
  unfold targetPolynomials targetCoords
  dsimp only
  split_ifs
  · have hrecord := aeval_coordinatePolynomials (imaginaryPolynomial G.1) x
    rw [aeval_imaginaryPolynomial] at hrecord
    exact congrFun (congrFun hrecord ((targetIndexEquiv n).symm a).2.1)
      ((targetIndexEquiv n).symm a).2.2
  · have hrecord := aeval_coordinatePolynomials (imaginaryPolynomial G.2) x
    rw [aeval_imaginaryPolynomial] at hrecord
    exact congrFun (congrFun hrecord ((targetIndexEquiv n).symm a).2.1)
      ((targetIndexEquiv n).symm a).2.2

end CompactIncidence
