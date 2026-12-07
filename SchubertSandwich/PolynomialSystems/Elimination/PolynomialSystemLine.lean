import SchubertSandwich.PolynomialSystems.Elimination.ProjectiveCertificate
import Mathlib.Algebra.MvPolynomial.CommRing

/-! # The coefficient polynomial along a line of systems -/

namespace PolynomialSystems

open MvPolynomial

variable {σ K : Type*}

/-- A parameter polynomial whose specializations interpolate from `p` to `q`. -/
noncomputable def polynomialLine [CommRing K] (p q : MvPolynomial σ K) : MvPolynomial σ
  (Polynomial K) :=
  map Polynomial.C p + C Polynomial.X * (map Polynomial.C q - map Polynomial.C p)

/-- A coefficient homomorphism carries the entire interpolation to the
interpolation of the images. -/
theorem map_polynomialLine {L : Type*} [CommRing K] [CommRing L] (φ : K →+* L)
    (p q : MvPolynomial σ K) :
    map (Polynomial.mapRingHom φ) (polynomialLine p q) =
      polynomialLine (map φ p) (map φ q) := by
  have h : (Polynomial.mapRingHom φ).comp Polynomial.C = Polynomial.C.comp φ := by
    apply RingHom.ext
    intro k
    change (Polynomial.C k).map φ = Polynomial.C (φ k)
    rw [Polynomial.map_C]
  simp only [polynomialLine, map_mul, map_sub, map_add, map_C, map_map, h,
    Polynomial.coe_mapRingHom, Polynomial.map_X]

variable [Field K]

/-- Specializing the interpolation parameter is the pointwise affine combination. -/
theorem specializePolynomial_line (p q : MvPolynomial σ K) (t : K) :
    specializePolynomial t (polynomialLine p q) = p + C t * (q - p) := by
  change map (Polynomial.evalRingHom t) (map Polynomial.C p + C Polynomial.X *
    (map Polynomial.C q - map Polynomial.C p)) = _
  have ht : Polynomial.evalRingHom t Polynomial.X = t := Polynomial.eval_X
  simp only [map_add, map_sub, map_mul, map_C, ht]
  change specializePolynomial t (map Polynomial.C p) + C t *
    (specializePolynomial t (map Polynomial.C q) - specializePolynomial t (map Polynomial.C p)) = _
  rw [specializePolynomial_const, specializePolynomial_const]

/-- At zero the interpolation gives the first system. -/
@[simp] theorem specializePolynomial_line_zero (p q : MvPolynomial σ K) :
    specializePolynomial 0 (polynomialLine p q) = p := by simp [specializePolynomial_line]

/-- At one the interpolation gives the second system. -/
@[simp] theorem specializePolynomial_line_one (p q : MvPolynomial σ K) :
    specializePolynomial 1 (polynomialLine p q) = q := by
  rw [specializePolynomial_line, map_one, one_mul]
  abel

/-- The whole line retains a common total-degree bound of its endpoints. -/
theorem specializePolynomial_line_degree_le {p q : MvPolynomial σ K} {d : ℕ}
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) (t : K) :
    (specializePolynomial t (polynomialLine p q)).totalDegree ≤ d := by
  rw [specializePolynomial_line]
  refine (totalDegree_add _ _).trans (max_le hp ((totalDegree_mul _ _).trans ?_))
  rw [totalDegree_C, zero_add]
  exact (totalDegree_sub _ _).trans (max_le hq hp)

end PolynomialSystems
