import SchubertSandwich.CompactIncidence.SchubertEuclideanBounds

/-! # Global Euclidean bounds for the canonical incidence map

The two output matrices carry their Frobenius norms. The displayed square
root of the sum of their squared norms is the Euclidean pair norm.
Every estimate holds on the full real source, including radial neighborhoods
and all angular lifts.
-/

noncomputable section

namespace CompactIncidence

open Schubert.FinPermutation RationalRotations
open scoped Matrix.Norms.Frobenius

/-- The canonical incidence map with the Euclidean source norm. -/
def schubertEuclideanIncidence {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v) :
    EuclideanSpace ℝ (Fin (2 * (n * n))) →
      Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ :=
  fun x => schubertIncidence u v w hbalanced (WithLp.ofLp x)

private theorem euclidean_matrixPair_le {n : ℕ}
    (p : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ) :
    Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) ≤ 2 * ‖p‖ := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have h₁ : ‖p.1‖ ^ 2 ≤ ‖p‖ ^ 2 := by
    gcongr
    exact norm_fst_le p
  have h₂ : ‖p.2‖ ^ 2 ≤ ‖p‖ ^ 2 := by
    gcongr
    exact norm_snd_le p
  nlinarith [sq_nonneg ‖p‖]

/-- The W differential has global Euclidean bound `40 sqrt(d)`. -/
theorem norm_fderiv_schubertEucIncidence_le {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v)
    (x a : EuclideanSpace ℝ (Fin (2 * (n * n)))) :
    let D := fderiv ℝ (schubertEuclideanIncidence u v w hbalanced) x a
    Real.sqrt (‖D.1‖ ^ 2 + ‖D.2‖ ^ 2) ≤
      40 * Real.sqrt ((2 * (n * n) : ℕ) : ℝ) * ‖a‖ := by
  let words := schubertWords u v w
  let S := schubertEuclideanSource u v w hbalanced
  let f := incidenceMap (incidenceRho u) words
  have hf : ContDiff ℝ 2 f := contDiff_incidenceMap 2 (incidenceRho u) words
  have hfun : schubertEuclideanIncidence u v w hbalanced = fun y => f (S y) := rfl
  dsimp only
  rw [hfun]
  have heq : fderiv ℝ (fun y => f (S y)) x a = fderiv ℝ f (S x) (S a) := by
    exact fderiv_comp_linear_apply S (hf.differentiable (by norm_num) (S x)) a
  rw [heq]
  calc
    Real.sqrt (‖(fderiv ℝ f (S x) (S a)).1‖ ^ 2 +
        ‖(fderiv ℝ f (S x) (S a)).2‖ ^ 2) ≤
        2 * ‖fderiv ℝ f (S x) (S a)‖ := euclidean_matrixPair_le _
    _ ≤ 2 * (20 * Real.sqrt words.dimension * Real.sqrt (∑ i, (S a i) ^ 2)) :=
      mul_le_mul_of_nonneg_left
        (norm_fderiv_incidenceMap_euclidean_le (incidenceRho_mem_unitaryGroup u)
          words (S x) (S a)) (by norm_num)
    _ = _ := by
      rw [schubertEuclideanSource_norm u v w hbalanced a,
        show words.dimension = 2 * (n * n) from schubertWords_dimension u v w hbalanced]
      ring

/-- The W Hessian has global Euclidean bound `800d`. -/
theorem norm_second_schubertEucIncidence_le {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v)
    (x a b : EuclideanSpace ℝ (Fin (2 * (n * n)))) :
    let D := fderiv ℝ (fderiv ℝ (schubertEuclideanIncidence u v w hbalanced)) x a b
    Real.sqrt (‖D.1‖ ^ 2 + ‖D.2‖ ^ 2) ≤
      800 * ((2 * (n * n) : ℕ) : ℝ) * ‖a‖ * ‖b‖ := by
  let words := schubertWords u v w
  let S := schubertEuclideanSource u v w hbalanced
  let f := incidenceMap (incidenceRho u) words
  have hf : ContDiff ℝ 2 f := contDiff_incidenceMap 2 (incidenceRho u) words
  have hfun : schubertEuclideanIncidence u v w hbalanced = fun y => f (S y) := rfl
  dsimp only
  rw [hfun]
  have heq : fderiv ℝ (fderiv ℝ (fun y => f (S y))) x a b =
      fderiv ℝ (fderiv ℝ f) (S x) (S a) (S b) := by
    exact secondFDeriv_comp_linear_apply S hf x a b
  rw [heq]
  calc
    Real.sqrt (‖(fderiv ℝ (fderiv ℝ f) (S x) (S a) (S b)).1‖ ^ 2 +
        ‖(fderiv ℝ (fderiv ℝ f) (S x) (S a) (S b)).2‖ ^ 2) ≤
        2 * ‖fderiv ℝ (fderiv ℝ f) (S x) (S a) (S b)‖ := euclidean_matrixPair_le _
    _ ≤ 2 * (400 * words.dimension * Real.sqrt (∑ i, (S a i) ^ 2) *
        Real.sqrt (∑ i, (S b i) ^ 2)) := mul_le_mul_of_nonneg_left
      (incidenceMap.second_euclidean_bound (incidenceRho_mem_unitaryGroup u)
        words (S x) (S a) (S b)) (by norm_num)
    _ = _ := by
      rw [schubertEuclideanSource_norm u v w hbalanced a,
        schubertEuclideanSource_norm u v w hbalanced b,
        show words.dimension = 2 * (n * n) from schubertWords_dimension u v w hbalanced]
      ring

private theorem incidence_coefficients_le (d : ℕ) :
    40 * Real.sqrt (d : ℝ) ≤ euclideanBound d ∧
      800 * (d : ℝ) ≤ euclideanBound d := by
  have hsq : (d : ℝ) ≤ (d : ℝ) ^ 2 := by
    exact_mod_cast (show d ≤ d ^ 2 by simpa only [pow_two] using Nat.le_mul_self d)
  have hsqrt : Real.sqrt (d : ℝ) ≤ d :=
    Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg d, hsq⟩
  simp only [coe_euclideanBound]
  constructor
  · nlinarith [sq_nonneg (d : ℝ)]
  · nlinarith [sq_nonneg (d : ℝ)]

/-- A single constant controls all first and second Euclidean derivatives of
the W, F and p on the entire real source. The W inequalities display
the exact Euclidean pair norm applied to arbitrary directions. -/
theorem schubertEuclidean_common_bounds {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : length w = length u + length v)
    (x a b : EuclideanSpace ℝ (Fin (2 * (n * n)))) :
    let K : ℝ := euclideanBound (2 * (n * n))
    let D := fderiv ℝ (schubertEuclideanIncidence u v w hbalanced) x a
    let D₂ := fderiv ℝ (fderiv ℝ (schubertEuclideanIncidence u v w hbalanced)) x a b
    Real.sqrt (‖D.1‖ ^ 2 + ‖D.2‖ ^ 2) ≤ K * ‖a‖ ∧
    Real.sqrt (‖D₂.1‖ ^ 2 + ‖D₂.2‖ ^ 2) ≤ K * ‖a‖ * ‖b‖ ∧
    ‖fderiv ℝ (schubertEuclideanCoords u v w hbalanced) x‖ ≤ K ∧
    ‖fderiv ℝ (fderiv ℝ (schubertEuclideanCoords u v w hbalanced)) x‖ ≤ K ∧
    ‖fderiv ℝ (schubertEuclideanMarker u v w hbalanced) x‖ ≤ K ∧
    ‖fderiv ℝ (fderiv ℝ (schubertEuclideanMarker u v w hbalanced)) x‖ ≤ K :=
  ⟨(norm_fderiv_schubertEucIncidence_le u v w hbalanced x a).trans
      (mul_le_mul_of_nonneg_right (incidence_coefficients_le _).1 (norm_nonneg a)),
    (norm_second_schubertEucIncidence_le u v w hbalanced x a b).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (incidence_coefficients_le _).2 (norm_nonneg a))
        (norm_nonneg b)),
    schubertEucCoords_deriv_norm_le u v w hbalanced x,
    schubertEucCoords_second_norm_le u v w hbalanced x,
    schubertEucMarker_deriv_norm_le u v w hbalanced x,
    schubertEucMarker_second_norm_le u v w hbalanced x⟩

end CompactIncidence
