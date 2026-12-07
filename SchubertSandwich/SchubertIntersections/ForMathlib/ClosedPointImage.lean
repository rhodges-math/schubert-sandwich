import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Rational points in images over an algebraically closed field

A nonempty closed fiber of a morphism between schemes locally of finite type
over an algebraically closed field contains a closed point. The existing
closed-point equivalence turns this into a rational point in the same fiber.

## Main results

* `exists_point_lift_of_mem_range` lifts a rational target point lying in the image.
-/

noncomputable section

namespace AlgebraicGeometry

open CategoryTheory TopologicalSpace

universe u

/-- A rational target point in the image has a rational preimage over an algebraically
closed field. -/
theorem exists_point_lift_of_mem_range {K : Type u} [Field K] [IsAlgClosed K]
    {X Y : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of K))
    (q : Y ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType p] [LocallyOfFiniteType q]
    (f : X ⟶ Y) (hf : f ≫ q = p) (y : Spec (CommRingCat.of K) ⟶ Y)
    (hy : y ≫ q = 𝟙 _) (himage : y (IsLocalRing.closedPoint K) ∈ Set.range f) :
    ∃ x : Spec (CommRingCat.of K) ⟶ X, x ≫ p = 𝟙 _ ∧ x ≫ f = y := by
  let : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace p
  have hyclosed : IsClosed {y (IsLocalRing.closedPoint K)} :=
    ((pointEquivClosedPoint q) ⟨y, hy⟩).prop
  have hfiber : (f ⁻¹' {y (IsLocalRing.closedPoint K)}).Nonempty := by
    obtain ⟨a, ha⟩ := himage
    exact ⟨a, ha⟩
  obtain ⟨a, ha, hac⟩ := nonempty_inter_closedPoints hfiber
    (hyclosed.preimage f.continuous).isLocallyClosed
  change IsClosed {a} at hac
  change f a = y (IsLocalRing.closedPoint K) at ha
  refine ⟨pointOfClosedPoint p a hac, pointOfClosedPoint_comp p a hac, ?_⟩
  apply ext_of_apply_closedPoint_eq q
  · rw [Category.assoc, hf]
    exact pointOfClosedPoint_comp p a hac
  · exact hy
  · change f (pointOfClosedPoint p a hac (IsLocalRing.closedPoint K)) = _
    exact (congrArg f
      (pointOfClosedPoint_apply p a hac (IsLocalRing.closedPoint K))).trans ha

end AlgebraicGeometry
