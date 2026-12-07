import SchubertSandwich.PolynomialSystems.Elimination.NestedGradientLine
import SchubertSandwich.PolynomialSystems.Elimination.NestedCoefficients
import SchubertSandwich.PolynomialSystems.Elimination.DropLiftCoordinate

/-! # Nested resultants and projected coefficient addresses -/

namespace PolynomialSystems

open MvPolynomial

variable {K : Type*} [CommRing K] {n : ℕ}

/-- The gradient pencil over the ring of the original coefficients. -/
noncomputable def gradientPencil (P : MvPolynomial (Fin n) (Polynomial K))
    (q : MvPolynomial (Fin n) K) (i : Fin n) : MvPolynomial (Fin n) (Polynomial (Polynomial K)) :=
  pderiv i (polynomialLine P (map Polynomial.C q))

/-- Casting the coefficients commutes with the two-parameter gradient pencil. -/
theorem map_gradientPencil {L : Type*} [CommRing L] (f : K →+* L)
    (P : MvPolynomial (Fin n) (Polynomial K)) (q : MvPolynomial (Fin n) K) (i : Fin n) :
    map (Polynomial.mapRingHom (Polynomial.mapRingHom f)) (gradientPencil P q i) =
      gradientPencil (map (Polynomial.mapRingHom f) P) (map f q) i := by
  let F := Polynomial.mapRingHom f
  have h : F.comp Polynomial.C = Polynomial.C.comp f := by
    apply RingHom.ext
    intro x
    change (Polynomial.C x).map f = Polynomial.C (f x)
    rw [Polynomial.map_C]
  have hq : map F (map Polynomial.C q) = map Polynomial.C (map f q) := by
    rw [map_map, h, ← map_map]
  change map (Polynomial.mapRingHom F) (gradientPencil P q i) =
    gradientPencil (map F P) (map f q) i
  rw [gradientPencil, gradientPencil, ← pderiv_map, map_polynomialLine, hq]

/-- The real pencil cast to complex coefficients is the one used in the factorization. -/
theorem nestedGradientLine_eq_map (P : MvPolynomial (Fin n) (Polynomial ℝ))
    (q : MvPolynomial (Fin n) ℝ) (i : Fin n) :
    nestedGradientLine P q i =
      map (Polynomial.mapRingHom (Polynomial.mapRingHom Complex.ofRealHom)) (gradientPencil P q i)
        := by
  rw [map_gradientPencil, gradientPencil, nestedGradientLine, map_map]

/-- Read a coefficient of the extra coordinate, using the chart coordinate
as the first of the remaining projective coordinates. -/
noncomputable def dropLiftCoefficient
    (P : MvPolynomial (Option (Fin (n + 1))) K) (ell : ℕ) :
    MvPolynomial (Option (Fin n)) K :=
  (optionEquivLeft K _ (rename (dropLiftCoordinateEquiv n) P)).coeff ell

/-- Reading the extra coordinate's coefficient commutes with a map of rings. -/
theorem map_dropLiftCoefficient {L : Type*} [CommRing L] (f : K →+* L)
    (P : MvPolynomial (Option (Fin (n + 1))) K) (ell : ℕ) :
    map f (dropLiftCoefficient P ell) = dropLiftCoefficient (map f P) ell := by
  apply MvPolynomial.ext
  intro e
  rw [coeff_map, dropLiftCoefficient, dropLiftCoefficient, optionEquivLeft_coeff_coeff,
    optionEquivLeft_coeff_coeff, ← map_rename, coeff_map]

/-- The three coefficient addresses in Renegar's projected resultant. -/
noncomputable def projectedGradientCoefficient
    (P : MvPolynomial (Fin (n + 1)) (Polynomial K)) (q : MvPolynomial (Fin (n + 1)) K)
    (d k j ell : ℕ) : MvPolynomial (Option (Fin n)) K :=
  dropLiftCoefficient (nestedCoefficient (symbolicResultant (gradientPencil P q) d) k j) ell

/-- Each projected resultant coefficient can be computed over the original ring. -/
theorem map_projectedGradientCoefficient {L : Type*} [CommRing L] (f : K →+* L)
    (P : MvPolynomial (Fin (n + 1)) (Polynomial K)) (q : MvPolynomial (Fin (n + 1)) K)
    (d k j ell : ℕ) :
    map f (projectedGradientCoefficient P q d k j ell) =
      projectedGradientCoefficient (map (Polynomial.mapRingHom f) P) (map f q) d k j ell := by
  simp only [projectedGradientCoefficient, map_dropLiftCoefficient, map_nestedCoefficient,
    map_symbolicResultant, map_gradientPencil]

end PolynomialSystems
