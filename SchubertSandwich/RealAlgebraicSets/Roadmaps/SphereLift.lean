import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Real.Sqrt
import SchubertSandwich.RealAlgebraicSets.AlgebraicZeroSets

/-! # A bounded sphere lift of an algebraic set -/

namespace RealAlgebraicSets

open MvPolynomial Set
open scoped ENNReal

variable {k : ℕ}

/-- Forget the first, added coordinate of a point in the sphere lift. -/
def sphereProjection (x : EuclideanSpace ℝ (Fin (k + 1))) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 (fun i => x i.succ)

private lemma continuous_sphereProjection :
    Continuous (sphereProjection (k := k)) := by
  unfold sphereProjection
  exact (PiLp.continuous_toLp 2 (fun _ : Fin k => ℝ)).comp
    (continuous_pi fun i => PiLp.continuous_apply 2 (fun _ : Fin (k + 1) => ℝ) i.succ)

/-- Forgetting the added coordinate cannot increase the Euclidean distance. -/
theorem lipschitzWith_one_sphereProjection :
    LipschitzWith 1 (sphereProjection (k := k)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, EuclideanSpace.dist_eq]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_succ]
  change (∑ i : Fin k, dist (x i.succ) (y i.succ) ^ 2) ≤ _
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- The point above a Euclidean point on the upper hemisphere. -/
noncomputable def upperSphereLift (radius : ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin (k + 1)) :=
  WithLp.toLp 2 (Fin.cons (Real.sqrt (radius ^ 2 - ‖x‖ ^ 2)) x.ofLp)

private lemma continuous_upperSphereLift (radius : ℝ) :
    Continuous (upperSphereLift (k := k) radius) := by
  unfold upperSphereLift
  apply (PiLp.continuous_toLp 2 (fun _ : Fin (k + 1) => ℝ)).comp
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]
    fun_prop
  · simp only [Fin.cons_succ]
    exact PiLp.continuous_apply 2 (fun _ : Fin k => ℝ) j

/-- Projecting the upper sphere lift recovers the original coordinates. -/
@[simp] theorem sphereProjection_upperSphereLift (radius : ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    sphereProjection (upperSphereLift radius x) = x := by
  ext i
  change Fin.cons (α := fun _ : Fin (k + 1) => ℝ)
    (Real.sqrt (radius ^ 2 - ‖x‖ ^ 2)) x.ofLp i.succ = x.ofLp i
  rw [Fin.cons_succ]

/-- Add a sphere equation by taking the sum of the squares of the two equations. -/
noncomputable def sphereLiftPolynomial (p : MvPolynomial (Fin k) ℝ) (radius : ℝ) :
    MvPolynomial (Fin (k + 1)) ℝ :=
  (rename Fin.succ p) ^ 2 + ((∑ i : Fin (k + 1), (X i) ^ 2) - C (radius ^ 2)) ^ 2

/-- The lifted polynomial has degree bounded by the larger of four and
twice the original degree. -/
theorem totalDegree_sphereLiftPolynomial_le (p : MvPolynomial (Fin k) ℝ) (radius : ℝ) :
    (sphereLiftPolynomial p radius).totalDegree ≤ max (2 * p.totalDegree) 4 := by
  refine (totalDegree_add _ _).trans (max_le_max ?_ ?_)
  · exact (totalDegree_pow _ 2).trans (Nat.mul_le_mul_left _ (totalDegree_rename_le _ _))
  · change _ ≤ 2 * 2
    refine (totalDegree_pow _ 2).trans (Nat.mul_le_mul_left 2 ?_)
    refine (totalDegree_sub_C_le _ _).trans (totalDegree_finsetSum_le fun i _ => ?_)
    rw [totalDegree_X_pow]

/-- The zero set consists of the lifts on the sphere of points in the original zero set. -/
theorem mem_sphereLift_zeroLocus (p : MvPolynomial (Fin k) ℝ)
    (radius : ℝ) (x : EuclideanSpace ℝ (Fin (k + 1))) :
    x ∈ algebraicZeroSet (sphereLiftPolynomial p radius) ↔
      sphereProjection x ∈ algebraicZeroSet p ∧ ‖x‖ ^ 2 = radius ^ 2 := by
  simp only [algebraicZeroSet, mem_ofPred_eq, sphereLiftPolynomial, map_add, map_pow, eval_rename,
    map_sub, map_sum, eval_X, eval_C, EuclideanSpace.real_norm_sq_eq]
  change (eval (sphereProjection x).ofLp p ^ 2 +
    ((∑ i : Fin (k + 1), (x i) ^ 2) - radius ^ 2) ^ 2 = 0) ↔ _
  rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
  simp [sub_eq_zero]

/-- The sphere lift of any algebraic set is bounded. -/
theorem sphereLiftPolynomial_zeroSet_subset_ball (p : MvPolynomial (Fin k) ℝ) (radius : ℝ) :
    algebraicZeroSet (sphereLiftPolynomial p radius) ⊆ Metric.closedBall 0 |radius| := by
  intro x hx
  have hs := ((mem_sphereLift_zeroLocus p radius x).mp hx).2
  rw [Metric.mem_closedBall, dist_zero_right, ← abs_of_nonneg (norm_nonneg x)]
  exact sq_le_sq.mp hs.le

/-- Every original zero of norm at most the radius has an upper lift. -/
theorem upperSphereLift_mem_zeroSet (p : MvPolynomial (Fin k) ℝ) {radius : ℝ} (hR : 0 ≤ radius)
    {x : EuclideanSpace ℝ (Fin k)} (hx : x ∈ algebraicZeroSet p) (hn : ‖x‖ ≤ radius) :
    upperSphereLift radius x ∈ algebraicZeroSet (sphereLiftPolynomial p radius) := by
  refine (mem_sphereLift_zeroLocus _ _ _).mpr ⟨by simpa using hx, ?_⟩
  have hsq : 0 ≤ radius ^ 2 - ‖x‖ ^ 2 := by
    apply sub_nonneg.mpr
    rwa [sq_le_sq, abs_of_nonneg (norm_nonneg x), abs_of_nonneg hR]
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succ]
  simp only [upperSphereLift, PiLp.toLp_apply, Fin.cons_zero, Fin.cons_succ, Real.sq_sqrt hsq]
  rw [← EuclideanSpace.real_norm_sq_eq]
  ring

/-- Upper lifts of two points in the same component remain in the same
component whenever the original component fits inside the chosen radius. -/
theorem upperSphereLift_mem_connectedComponentIn (p : MvPolynomial (Fin k) ℝ)
    {radius : ℝ} (hR : 0 ≤ radius) {x y : EuclideanSpace ℝ (Fin k)}
    (hx : x ∈ algebraicZeroSet p) (hy : y ∈ connectedComponentIn (algebraicZeroSet p) x)
    (hsub : connectedComponentIn (algebraicZeroSet p) x ⊆ Metric.closedBall 0 radius) :
    upperSphereLift radius y ∈ connectedComponentIn (algebraicZeroSet (sphereLiftPolynomial p
      radius))
      (upperSphereLift radius x) := by
  let C := connectedComponentIn (algebraicZeroSet p) x
  have hconn : IsPreconnected (upperSphereLift radius '' C) :=
    isPreconnected_connectedComponentIn.image _ (continuous_upperSphereLift radius).continuousOn
  have hmap : upperSphereLift radius '' C ⊆ algebraicZeroSet (sphereLiftPolynomial p radius) := by
    rintro _ ⟨u, hu, rfl⟩
    exact upperSphereLift_mem_zeroSet p hR (connectedComponentIn_subset _ _ hu)
      (by simpa only [Metric.mem_closedBall, dist_zero_right] using hsub hu)
  exact hconn.subset_connectedComponentIn
    (mem_image_of_mem _ (mem_connectedComponentIn hx)) hmap (mem_image_of_mem _ hy)

/-- A component of the lifted zero set projects into the corresponding
component of the original zero set. -/
theorem sphereProjection_mapsTo_component (p : MvPolynomial (Fin k) ℝ)
    (radius : ℝ) {x : EuclideanSpace ℝ (Fin (k + 1))}
    (hx : x ∈ algebraicZeroSet (sphereLiftPolynomial p radius)) :
    MapsTo sphereProjection (connectedComponentIn (algebraicZeroSet (sphereLiftPolynomial p radius))
      x)
      (connectedComponentIn (algebraicZeroSet p) (sphereProjection x)) := by
  have himage : sphereProjection '' algebraicZeroSet (sphereLiftPolynomial p radius) ⊆
      algebraicZeroSet p := by
    rintro _ ⟨y, hy, rfl⟩
    exact ((mem_sphereLift_zeroLocus _ _ _).mp hy).1
  intro y hy
  exact connectedComponentIn_mono _ himage
    (continuous_sphereProjection.continuousOn.mapsTo_connectedComponentIn hx hy)

end RealAlgebraicSets
