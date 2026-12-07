import SchubertSandwich.FlagVarieties.Foundations.Schemes.SelectedPresentationMap

/-!
# Target transitions for selected quotient presentations

Equality of the quotient points produces a unique identification
of their free targets. It preserves every vector of the original source;
the inverse and triple-overlap laws follow from this property.
-/

noncomputable section

namespace FlagVarieties.Foundations.QuotientCharts

universe u

variable (R : Type u) [CommRing R] {A : Type u} [CommRing A] [Algebra R A]
  {n d : ℕ} (a b c : Fin d ↪ Fin n)
  (f g h : MvPolynomial (Fin d × Fin (n - d)) R →ₐ[R] A)

/-- The target change attached to two presentations of one quotient. -/
def selectedPresentationTransition (he : selectedChartPoint R a f = selectedChartPoint R b g) :
    (Fin d → A) ≃ₗ[A] (Fin d → A) :=
  quotientPresentationEquiv (selectedPresentationMap R a f) (selectedPresentationMap R b g)
    (selectedPresentationMap_surjective R a f) (selectedPresentationMap_surjective R b g)
    (by rw [selectedPresentationMap_ker, selectedPresentationMap_ker, he])


/-- The presentation transition carries the first quotient presentation to the second. -/
theorem selectedPresentationTransition_comp
    (he : selectedChartPoint R a f = selectedChartPoint R b g) :
    (selectedPresentationTransition R a b f g he).toLinearMap.comp
        (selectedPresentationMap R a f) = selectedPresentationMap R b g :=
  quotientPresentationEquiv_comp _ _ _ _ _


/-- The regular determinant-open transition has exactly the same quotient point. -/
theorem selectedChartPoint_transition
    (hab : IsUnit (f (selectedPolynomialBlock R a b).det)) :
    selectedChartPoint R a f =
      selectedChartPoint R b (selectedChartTransitionHom R a b f hab) := by
  apply (grassmannianTransportEquiv (selectedCoordinateEquiv (R := A) b)).injective
  exact (selectedChartTransitionHom_represents R a b f hab _
    (selectedChartPoint_presented R a f)).symm.trans
      (selectedChartPoint_presented R b _)


end FlagVarieties.Foundations.QuotientCharts
