import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.MvPolynomial.Basic
import SchubertSandwich.FlagVarieties.LineBundle.Model

/-! # Flatness of the Borel coordinate ring over the coefficient ring -/

noncomputable section

namespace FlagVarieties

universe u

variable (R : Type u) [CommRing R] (n : ℕ)

private abbrev UpperIndex (n : ℕ) := {p : Fin n × Fin n // p.1 ≤ p.2}

private abbrev UpperPolynomials := MvPolynomial (UpperIndex n) R

private def upperGeneric : Matrix (Fin n) (Fin n) (UpperPolynomials R n) :=
  fun i j => if h : i ≤ j then MvPolynomial.X ⟨(i, j), h⟩ else 0

private def upperDet := (upperGeneric R n).det

private abbrev UpperLocalization := Localization.Away (upperDet R n)

private def localizedUpper : Matrix (Fin n) (Fin n) (UpperLocalization R n) :=
  (upperGeneric R n).map (algebraMap (UpperPolynomials R n) (UpperLocalization R n))

private theorem localizedUpper_isUnit : IsUnit (localizedUpper R n).det := by
  rw [localizedUpper, det_map_ringHom]
  exact IsLocalization.Away.algebraMap_isUnit (S := UpperLocalization R n) (upperDet R n)

private theorem localizedUpper_upper : (localizedUpper R n).BlockTriangular id := by
  intro i j h
  have hji : j < i := h
  simp only [localizedUpper, Matrix.map_apply, upperGeneric, dite_eq_right (not_le_of_gt hji),
    map_zero]

private def borelToUpper : BorelCoord R n →ₐ[R] UpperLocalization R n :=
  borelPointOfMatrix R (localizedUpper R n) (localizedUpper_isUnit R n) (localizedUpper_upper R n)

private def evaluateUpper : UpperPolynomials R n →ₐ[R] BorelCoord R n :=
  MvPolynomial.aeval fun p : UpperIndex n => borelMatrix R n p.val.1 p.val.2

private theorem evaluate_upperGeneric :
    (upperGeneric R n).map (evaluateUpper R n) = borelMatrix R n := by
  ext i j
  by_cases hij : i ≤ j
  · simp only [Matrix.map_apply, upperGeneric, dite_eq_left hij, evaluateUpper,
      MvPolynomial.aeval_X]
  · rw [Matrix.map_apply, show upperGeneric R n i j = 0 by
      exact dite_eq_right hij, map_zero]
    exact (borelMatrix_blockTriangular R n (lt_of_not_ge hij)).symm

private theorem evaluateUpper_det_isUnit : IsUnit (evaluateUpper R n (upperDet R n)) := by
  rw [upperDet, AlgHom.map_det]
  change IsUnit ((upperGeneric R n).map (evaluateUpper R n)).det
  rw [evaluate_upperGeneric]
  exact isUnit_det_borelMatrix R n

private def upperToBorel : UpperLocalization R n →ₐ[R] BorelCoord R n :=
  IsLocalization.Away.liftAlgHom (upperDet R n) (evaluateUpper_det_isUnit R n)

private theorem upperToBorel_map :
    (localizedUpper R n).map (upperToBorel R n) = borelMatrix R n := by
  rw [← evaluate_upperGeneric R n]
  ext i j
  exact IsLocalization.Away.lift_eq (upperDet R n) (evaluateUpper_det_isUnit R n)
    (upperGeneric R n i j)

private theorem upperToBorel_comp :
    (upperToBorel R n).comp (borelToUpper R n) = AlgHom.id R (BorelCoord R n) := by
  apply borelMatrix_algHom_ext
  calc
    _ = ((borelMatrix R n).map (borelToUpper R n)).map (upperToBorel R n) := rfl
    _ = _ := by
      simp only [borelToUpper, borelMatrix_map_borelPointOfMatrix, upperToBorel_map,
        AlgHom.coe_id, Matrix.map_id]

private theorem borelToUpper_comp :
    (borelToUpper R n).comp (upperToBorel R n) = AlgHom.id R (UpperLocalization R n) := by
  apply AlgHom.toRingHom_injective
  apply IsLocalization.ringHom_ext (Submonoid.powers (upperDet R n))
  let j := IsScalarTower.toAlgHom R (UpperPolynomials R n) (UpperLocalization R n)
  change (((borelToUpper R n).comp (upperToBorel R n)).comp j).toRingHom = j.toRingHom
  congr 1
  apply MvPolynomial.algHom_ext
  intro p
  have hp := congrFun (congrFun (upperToBorel_map R n) p.val.1) p.val.2
  simp only [Matrix.map_apply, localizedUpper, upperGeneric, dite_eq_left p.prop] at hp
  have hq := congrFun (congrFun
    (borelMatrix_map_borelPointOfMatrix R (localizedUpper R n) (localizedUpper_isUnit R n)
      (localizedUpper_upper R n)) p.val.1) p.val.2
  simp only [Matrix.map_apply, localizedUpper, upperGeneric, dite_eq_left p.prop] at hq
  exact (congrArg (borelToUpper R n) hp).trans hq

/-- The Borel scheme is flat over the coefficient ring, since its coordinate ring
is the localization of the polynomial ring in the upper triangular entries. -/
theorem borelCoord_flat : Module.Flat R (BorelCoord R n) :=
  Module.Flat.of_linearEquiv
    (AlgEquiv.ofAlgHom (borelToUpper R n) (upperToBorel R n)
      (borelToUpper_comp R n) (upperToBorel_comp R n)).toLinearEquiv

end FlagVarieties
