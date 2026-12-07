import SchubertSandwich.PolynomialSystems.Elimination.UsableProjection
import SchubertSandwich.PolynomialSystems.Elimination.HomogeneousSignSubstitution

/-! # Integer sign tests in the projective coordinate charts -/

namespace PolynomialSystems

open MvPolynomial

variable {n : ℕ}

/-- The common denominator and coordinate numerators of a Taylor chart,
computed using Hasse derivatives over the integers. -/
noncomputable def projectedChart {K : Type*} [CommRing K]
    (R : MvPolynomial (Option (Fin n)) K) (a m : ℕ) : Option (Fin n) → Polynomial K
  | none => Polynomial.C ((m + 1 : ℕ) : K) *
      Polynomial.hasseDeriv (m + 1) (projectToUnivariate (momentDirection a) R)
  | some i => Polynomial.hasseDeriv m (projectToUnivariate (momentDirection a) (pderiv (some i) R))

/-- Changing coefficients commutes with the Taylor chart. -/
theorem map_projectedChart {K L : Type*} [CommRing K] [CommRing L] (φ : K →+* L)
    (R : MvPolynomial (Option (Fin n)) K) (a m : ℕ) (i : Option (Fin n)) :
    (projectedChart R a m i).map φ = projectedChart (map φ R) a m i := by
  have h : φ ∘ (momentDirection (K := K) (n := n) a) = momentDirection a := by
    funext j
    simp only [Function.comp_apply, momentDirection, map_pow, map_natCast]
  cases i
  · have hScale : (Polynomial.C ((m + 1 : ℕ) : K)).map φ =
        Polynomial.C ((m + 1 : ℕ) : L) := by rw [Polynomial.map_C, map_natCast]
    simp only [projectedChart, Polynomial.map_mul, hScale,
      ← Polynomial.hasseDeriv_map, map_projectToUnivariate, h]
  · simp only [projectedChart, ← Polynomial.hasseDeriv_map, map_projectToUnivariate, h, pderiv_map]

/-- Even-degree homogenization replaces rational signs by polynomial signs in
the chart parameter. -/
noncomputable def chartSignPolynomial {K : Type*} [CommRing K] (g : MvPolynomial (Fin n) K)
  (degree : ℕ)
    (u : Option (Fin n) → Polynomial K) : Polynomial K :=
  aeval u (homogenizeAt degree g)

/-- The univariate chart test commutes with specialization in the base variables. -/
theorem map_chartSignPolynomial {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L)
    (g : MvPolynomial (Fin n) K) (degree : ℕ) (u : Option (Fin n) → Polynomial K) :
    (chartSignPolynomial g degree u).map f =
      chartSignPolynomial (map f g) degree (fun i => (u i).map f) := by
  let F := Polynomial.mapRingHom f
  have hF : F.comp (algebraMap K (Polynomial K)) = (algebraMap L (Polynomial L)).comp f := by
    apply RingHom.ext
    intro c
    change (Polynomial.C c).map f = Polynomial.C (f c)
    rw [Polynomial.map_C]
  change F (eval₂Hom (algebraMap K (Polynomial K)) u (homogenizeAt degree g)) = _
  rw [map_eval₂Hom, hF, ← eval₂Hom_map_hom, map_homogenizeAt]
  rfl

/-- The homogenized chart test has the affine sign at every nonzero denominator. -/
theorem sign_eval_chartSignPolynomial_real (g : MvPolynomial (Fin n) ℝ) {degree : ℕ}
    (hD : g.totalDegree ≤ degree) (he : Even degree) (u : Option (Fin n) → Polynomial ℝ) (t : ℝ)
    (hDen : (u none).eval t ≠ 0) :
    SignType.sign ((chartSignPolynomial g degree u).eval t) =
      SignType.sign (aeval (fun i => (u (some i)).eval t / (u none).eval t) g) := by
  have h := comp_aeval_apply (f := u) (Polynomial.aeval t) (homogenizeAt degree g)
  change (chartSignPolynomial g degree u).eval t =
    aeval (fun i => (u i).eval t) (homogenizeAt degree g) at h
  rw [h]
  exact sign_aeval_homogenizeAt_of_even g hD he _ hDen

private theorem aeval_map_intCast {σ : Type*} (p : MvPolynomial σ ℤ) (u : σ → ℝ) :
    aeval u (map (Int.castRingHom ℝ) p) = eval₂ (Int.castRingHom ℝ) u p := by
  change eval₂Hom (algebraMap ℝ ℝ) u (map (Int.castRingHom ℝ) p) = _
  rw [eval₂Hom_map_hom]
  rfl

end PolynomialSystems
