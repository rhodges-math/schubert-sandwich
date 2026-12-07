import SchubertSandwich.RealAlgebraicSets.CoordinateVariation
import Mathlib.Analysis.InnerProductSpace.PiL2
import SchubertSandwich.RealAlgebraicSets.Roadmaps.AlgebraicProjections

/-! # Euclidean length from coordinate variation -/

namespace RealAlgebraicSets

open Finset Set
open scoped ENNReal

variable {ι : Type*} [Fintype ι]

private theorem edist_le_sum_coordinate_edist (x y : EuclideanSpace ℝ ι) :
    edist x y ≤ ∑ j, edist (x j) (y j) := by
  simp only [edist_dist, EuclideanSpace.dist_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
  apply ENNReal.ofReal_le_ofReal
  refine (Real.sqrt_le_left (sum_nonneg fun _ _ => dist_nonneg)).2 ?_
  exact sum_sq_le_sq_sum_of_nonneg (fun _ _ => dist_nonneg)

/-- Euclidean path length is at most the sum of the variations of its
coordinate projections. -/
theorem euclidean_variation_le_sum {α : Type*} [LinearOrder α]
    (path : α → EuclideanSpace ℝ ι) (s : Set α) :
    eVariationOn path s ≤ ∑ j, eVariationOn (fun t => path t j) s := by
  rw [eVariationOn]
  apply iSup_le
  rintro ⟨n, u, hu, hus⟩
  calc
    ∑ i ∈ range n, edist (path (u (i + 1))) (path (u i))
        ≤ ∑ i ∈ range n, ∑ j, edist (path (u (i + 1)) j) (path (u i) j) :=
          sum_le_sum fun _ _ => edist_le_sum_coordinate_edist _ _
    _ = ∑ j, ∑ i ∈ range n, edist (path (u (i + 1)) j) (path (u i) j) := sum_comm
    _ ≤ _ := sum_le_sum fun j _ =>
      eVariationOn.sum_le (f := fun t => path t j) (n := n) hu hus

/-- Elimination equations for the coordinates of a continuous path bound
its length by the sum of the degree bounds times the value widths. -/
theorem euclideanVariation_le_of_polyRelations (path : ℝ → EuclideanSpace ℝ ι)
    {a b : ℝ} (hcontinuous : ContinuousOn path (Icc a b))
    (lo hi : ι → ℝ) (himage : ∀ j, MapsTo (fun t => path t j) (Icc a b) (Icc (lo j) (hi j)))
    (p : ι → Polynomial (Polynomial ℝ)) (hp : ∀ j, p j ≠ 0)
    (hrelations : ∀ j, ∀ t ∈ Icc a b, ((p j).map (Polynomial.evalRingHom (path t j))).eval t = 0) :
    eVariationOn path (Icc a b) ≤ ∑ j, ((p j).natDegree : ℝ≥0∞) * ENNReal.ofReal (hi j - lo j) :=
  (euclidean_variation_le_sum path _).trans (sum_le_sum fun j _ =>
    eVariationOn_le_of_polynomial_relation (p j) (hp j)
      (((EuclideanSpace.proj j).continuous).comp_continuousOn hcontinuous)
      (himage j) (hrelations j))

end RealAlgebraicSets
