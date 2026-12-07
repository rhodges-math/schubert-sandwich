import SchubertSandwich.FlagVarieties.Foundations.Schemes.GeneralLinearGrassmannianAffine

/-! Identity-matrix evaluation of the varying morphism. The group
scheme unit is the vendor's coordinate counit. -/

noncomputable section
namespace FlagVarieties.Foundations.QuotientCharts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Matrix
universe u
variable (R B : Type u) [CommRing R] [CommRing B] [Algebra R B] (n d : ℕ)

/-- The identity `B`-point of `GLₙ`, through the counit of `𝒪(GLₙ)`. -/
def generalLinearUnitAlgebraPoint :
    TauCeti.GeneralLinear.CoordinateRing R n →ₐ[R] B :=
  (Algebra.ofId R B).comp (TauCeti.GeneralLinear.counit R n)

/-- Evaluating the universal matrix at the unit algebra point gives the identity matrix. -/
theorem generalLinearMatrixAt_unit :
    generalLinearMatrixAt R B n (generalLinearUnitAlgebraPoint R B n) = 1 := by
  calc
    generalLinearMatrixAt R B n (generalLinearUnitAlgebraPoint R B n) =
        ((TauCeti.GeneralLinear.localizedGenericMatrix R n).map
          (TauCeti.GeneralLinear.counit R n)).map (Algebra.ofId R B) := by
      ext i j
      rfl
    _ = (1 : Matrix (Fin n) (Fin n) R).map (Algebra.ofId R B) := by
      rw [TauCeti.GeneralLinear.map_counit_localizedGenericMatrix]
    _ = 1 := by simp


end FlagVarieties.Foundations.QuotientCharts
