import SchubertSandwich.PolynomialSystems.Elimination.StationarityPolynomial
import SchubertSandwich.PolynomialSystems.Elimination.DiagonalMomentPolynomials
import SchubertSandwich.PolynomialSystems.Elimination.PolynomialSystemLine

/-! # Stationarity along the feasibility deformation -/

namespace PolynomialSystems

open MvPolynomial

variable {ι : Type*} {n : ℕ}

/-- The stationarity polynomial over the feasibility parameter. -/
noncomputable def deformedStationarityLine {K : Type*} [CommRing K]
    (f : MvPolynomial (Fin n) K) (g : ι → MvPolynomial (Fin n) K)
    (a : ι → K) (d : ℕ) (D : Finset ι) : MvPolynomial (Fin n) (Polynomial K) :=
  stationarityPolynomial (map Polynomial.C f)
    (fun i => polynomialLine (g i) (diagonalMomentConstraint d (a i))) D

/-- Specializing the deformation parameter specializes the stationarity polynomial. -/
theorem specializePoly_stationarityLine
    (f : MvPolynomial (Fin n) ℝ) (g : ι → MvPolynomial (Fin n) ℝ)
    (a : ι → ℝ) (d : ℕ) (D : Finset ι) (t : ℝ) :
    specializePolynomial t (deformedStationarityLine f g a d D) =
      stationarityPolynomial f
        (fun i => specializePolynomial t (polynomialLine (g i) (diagonalMomentConstraint d (a
          i)))) D := by
  rw [deformedStationarityLine, specializePolynomial, map_stationarityPolynomial]
  change stationarityPolynomial (specializePolynomial t (map Polynomial.C f)) _ D = _
  rw [specializePolynomial_const]
  rfl

/-- Moment constraints commute with maps of their coefficient rings. -/
theorem map_diagonalMomentConstraint {K L : Type*} [CommRing K] [CommRing L]
    (φ : K →+* L) (d : ℕ) (a : K) :
    map φ (diagonalMomentConstraint d a : MvPolynomial (Fin n) K) = diagonalMomentConstraint d (φ
      a) := by
  simp only [diagonalMomentConstraint, map_add, map_one, map_sum, map_mul, map_C, map_pow, map_X]

/-- The deformation is built over its original coefficient ring. -/
theorem map_deformedStationarityLine {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L)
    (f : MvPolynomial (Fin n) K) (g : ι → MvPolynomial (Fin n) K)
    (a : ι → K) (d : ℕ) (D : Finset ι) :
    map (Polynomial.mapRingHom φ) (deformedStationarityLine f g a d D) =
      deformedStationarityLine (map φ f) (fun i => map φ (g i)) (φ ∘ a) d D := by
  have h : (Polynomial.mapRingHom φ).comp Polynomial.C = Polynomial.C.comp φ := by
    apply RingHom.ext
    intro z
    change (Polynomial.C z).map φ = Polynomial.C (φ z)
    rw [Polynomial.map_C]
  simp only [deformedStationarityLine, map_stationarityPolynomial, map_map, h, map_polynomialLine,
    map_diagonalMomentConstraint, Function.comp_apply]

/-- Casting the family to complex coefficients gives the same pencil with cast
initial polynomials and row values. -/
theorem map_deformedStationarityLine_complex
    (f : MvPolynomial (Fin n) ℝ) (g : ι → MvPolynomial (Fin n) ℝ)
    (a : ι → ℝ) (d : ℕ) (D : Finset ι) :
    map (Polynomial.mapRingHom Complex.ofRealHom) (deformedStationarityLine f g a d D) =
      stationarityPolynomial (map (Polynomial.C.comp Complex.ofRealHom) f)
        (fun i => polynomialLine (map Complex.ofRealHom (g i)) (diagonalMomentConstraint d (a i :
          ℂ))) D := by
  have h : (Polynomial.mapRingHom Complex.ofRealHom).comp Polynomial.C =
      Polynomial.C.comp Complex.ofRealHom := by
    apply RingHom.ext
    intro z
    change (Polynomial.C z).map Complex.ofRealHom = Polynomial.C (Complex.ofRealHom z)
    rw [Polynomial.map_C]
  simp only [deformedStationarityLine, map_stationarityPolynomial, map_map, h,
    map_polynomialLine, map_diagonalMomentConstraint, Complex.ofRealHom_eq_coe]

/-- A complex specialization of the feasibility pencil evaluates each constraint
before forming the stationarity polynomial. -/
theorem specialize_stationarityLine_complex
    (f : MvPolynomial (Fin n) ℝ) (g : ι → MvPolynomial (Fin n) ℝ)
    (a : ι → ℝ) (d : ℕ) (D : Finset ι) (t : ℂ) :
    specializePolynomial t (map (Polynomial.mapRingHom Complex.ofRealHom)
      (deformedStationarityLine f g a d D)) =
      stationarityPolynomial (map Complex.ofRealHom f)
        (fun i => specializePolynomial t (polynomialLine (map Complex.ofRealHom (g i))
          (diagonalMomentConstraint d (a i : ℂ)))) D := by
  let F := map Complex.ofRealHom f
  let G : ι → MvPolynomial (Fin n) (Polynomial ℂ) := fun i =>
    polynomialLine (map Complex.ofRealHom (g i)) (diagonalMomentConstraint d (a i : ℂ))
  have h : map (Polynomial.mapRingHom Complex.ofRealHom) (deformedStationarityLine f g a d D) =
      stationarityPolynomial (map Polynomial.C F) G D := by
    rw [map_deformedStationarityLine_complex]
    unfold F
    rw [map_map]
  rw [h]
  change map (Polynomial.evalRingHom t) (stationarityPolynomial (map Polynomial.C F) G D) = _
  rw [map_stationarityPolynomial]
  change stationarityPolynomial (specializePolynomial t (map Polynomial.C F))
    (fun i => specializePolynomial t (G i)) D = _
  rw [specializePolynomial_const]

/-- The stationarity family retains the same total-degree bound at every complex
parameter specialization. -/
theorem stationarityLine_complex_degree_le
    (f : MvPolynomial (Fin n) ℝ) (g : ι → MvPolynomial (Fin n) ℝ)
    (a : ι → ℝ) (d : ℕ) (D : Finset ι) (t : ℂ)
    (hf : f.totalDegree ≤ d) (hg : ∀ i ∈ D, (g i).totalDegree ≤ d) :
    (specializePolynomial t (map (Polynomial.mapRingHom Complex.ofRealHom)
      (deformedStationarityLine f g a d D))).totalDegree ≤ 2 * d * (1 + D.card) := by
  let F := map Complex.ofRealHom f
  let G := fun i : ι => specializePolynomial t (polynomialLine (map Complex.ofRealHom (g i))
    (diagonalMomentConstraint d (a i : ℂ)))
  have h : specializePolynomial t (map (Polynomial.mapRingHom Complex.ofRealHom)
      (deformedStationarityLine f g a d D)) = stationarityPolynomial F G D :=
    specialize_stationarityLine_complex f g a d D t
  rw [h]
  have castDegree (p : MvPolynomial (Fin n) ℝ) :
      (map Complex.ofRealHom p).totalDegree ≤ p.totalDegree :=
    Finset.sup_mono (support_map_subset _ _)
  have hF : F.totalDegree ≤ d := (castDegree f).trans hf
  have hG (i : ι) (hi : i ∈ D) : (G i).totalDegree ≤ d := by
    change (specializePolynomial t (polynomialLine (map Complex.ofRealHom (g i))
      (diagonalMomentConstraint d (a i : ℂ)))).totalDegree ≤ d
    exact specializePolynomial_line_degree_le ((castDegree (g i)).trans (hg i hi))
      (diagonalMomentConstraint_degree_le d _) t
  exact stationarityPolynomial_totalDegree_le F G D d hF hG

end PolynomialSystems
