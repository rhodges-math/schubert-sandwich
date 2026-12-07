import SchubertSandwich.AlgebraicAlgorithms.Algebra.Routing.LiftCoefficientAddresses
import Mathlib.Algebra.MvPolynomial.CommRing

/-! # Flattening the stationarity resultant over the integer coefficient ring -/

namespace PolynomialSystems

open MvPolynomial

variable {n b : ℕ}

private abbrev BasePolynomial (b : ℕ) := MvPolynomial (Fin b) ℤ
private abbrev FlatPolynomial (n b : ℕ) := MvPolynomial (Fin (n + 1 + (b + 2))) ℤ

/-- The stationarity equations carry the two deformation parameters in the
same ring as the base and linear-form variables. -/
noncomputable def flatGradientEquations
    (p : MvPolynomial (Fin n) (Polynomial (BasePolynomial b)))
    (q : MvPolynomial (Fin n) (BasePolynomial b)) : Fin n → MvPolynomial (Fin n)
      (FlatPolynomial n b) :=
  fun i => map (flattenResultant n b) (map C (gradientPencil p q i))

/-- The formal coefficients of the linear form have their own coordinates. -/
noncomputable def flatGradientLinearForm (n b : ℕ) : Option (Fin n) → FlatPolynomial n b :=
  fun i => flattenResultant n b (X i)

/-- Applying the ring map before the resultant determinant preserves every coefficient. -/
theorem flatGradientResultant_eq
    (p : MvPolynomial (Fin n) (Polynomial (BasePolynomial b)))
    (q : MvPolynomial (Fin n) (BasePolynomial b)) (d : ℕ) :
    affineResultant (flatGradientEquations p q) d (flatGradientLinearForm n b) =
      flattenResultant n b (symbolicResultant (gradientPencil p q) d) := by
  let baseRing : CommRing (BasePolynomial b) := inferInstance
  let innerRing : CommRing (Polynomial (BasePolynomial b)) := Polynomial.commRing
  let outerRing : CommRing (Polynomial (Polynomial (BasePolynomial b))) := Polynomial.commRing
  let G : Fin n → MvPolynomial (Fin n) (MvPolynomial (Option (Fin n))
    (Polynomial (Polynomial (BasePolynomial b)))) := fun i => map C (gradientPencil p q i)
  let Φ := flattenResultant (R := ℤ) n b
  have h : Φ (affineResultant G d X) =
      affineResultant (fun i => map Φ (G i)) d (fun i => Φ (X i)) := map_affineResultant Φ G d X
  exact h.symm

end PolynomialSystems
