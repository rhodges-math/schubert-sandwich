import SchubertSandwich.PolynomialSystems.Elimination.IsolatedZeroResultantEncoding
import SchubertSandwich.PolynomialSystems.Elimination.NestedParameterOrder

/-! # Sampling gradients with a second coefficient parameter -/

namespace PolynomialSystems

open MvPolynomial

variable {n : ℕ}

/-- The affine interpolation of a real coefficient family with the perturbing
polynomial, differentiated in the original variables. -/
noncomputable def nestedGradientLine
    (P : MvPolynomial (Fin n) (Polynomial ℝ)) (q : MvPolynomial (Fin n) ℝ) (i : Fin n) :
    MvPolynomial (Fin n) (Polynomial (Polynomial ℂ)) :=
  pderiv i (polynomialLine (map (Polynomial.mapRingHom Complex.ofRealHom) P)
    (map (Polynomial.C.comp Complex.ofRealHom) q))

private theorem eval_complex_map_comm (t : ℝ) :
    (Polynomial.evalRingHom (t : ℂ)).comp (Polynomial.mapRingHom Complex.ofRealHom) =
      Complex.ofRealHom.comp (Polynomial.evalRingHom t) := by
  ext <;> simp

/-- A real specialization of the coefficient parameter is the one-parameter
gradient family for the corresponding real polynomial. -/
theorem specializeInnerParam_gradientLine
    (P : MvPolynomial (Fin n) (Polynomial ℝ)) (q : MvPolynomial (Fin n) ℝ) (t : ℝ) (i : Fin n) :
    specializeInnerParameter (t : ℂ) (nestedGradientLine P q i) =
      realGradientLine (specializePolynomial t P) q i := by
  have hconst :
      (Polynomial.evalRingHom (t : ℂ)).comp (Polynomial.C.comp Complex.ofRealHom) =
        Complex.ofRealHom := by
    apply RingHom.ext
    intro k
    simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_C]
  rw [specializeInnerParameter, nestedGradientLine, ← pderiv_map, map_polynomialLine,
    map_map, map_map, eval_complex_map_comm t, ← map_map, hconst]
  rfl

private theorem specializeInner_gradientLine_complex
    (P : MvPolynomial (Fin n) (Polynomial ℝ)) (q : MvPolynomial (Fin n) ℝ)
    (t : ℂ) (i : Fin n) :
    specializeInnerParameter t (nestedGradientLine P q i) =
      pderiv i (polynomialLine
        (specializePolynomial t (map (Polynomial.mapRingHom Complex.ofRealHom) P))
        (map Complex.ofRealHom q)) := by
  have hconst :
      (Polynomial.evalRingHom t).comp (Polynomial.C.comp Complex.ofRealHom) =
        Complex.ofRealHom := by
    apply RingHom.ext
    intro k
    simp only [RingHom.comp_apply, Polynomial.coe_evalRingHom, Polynomial.eval_C]
  have hq : map (Polynomial.evalRingHom t) (map (Polynomial.C.comp Complex.ofRealHom) q) =
      map Complex.ofRealHom q := by
    rw [map_map, hconst]
  rw [specializeInnerParameter, nestedGradientLine, ← pderiv_map, map_polynomialLine, hq]
  rfl

private theorem specializeBoth_nestedGradientLine
    (P : MvPolynomial (Fin n) (Polynomial ℝ)) (q : MvPolynomial (Fin n) ℝ)
    (t s : ℂ) (i : Fin n) :
    specializePolynomial s (specializeInnerParameter t (nestedGradientLine P q i)) =
      pderiv i (specializePolynomial s (polynomialLine
        (specializePolynomial t (map (Polynomial.mapRingHom Complex.ofRealHom) P))
        (map Complex.ofRealHom q))) := by
  rw [specializeInner_gradientLine_complex]
  let R := polynomialLine
    (specializePolynomial t (map (Polynomial.mapRingHom Complex.ofRealHom) P))
    (map Complex.ofRealHom q)
  change map (Polynomial.evalRingHom s) (pderiv i R) = pderiv i (map (Polynomial.evalRingHom s) R)
  exact pderiv_map.symm

/-- The two parameters preserve the common degree bound, with one degree lost
to the derivative. -/
theorem nestedGradientLine_degree_le
    (P : MvPolynomial (Fin n) (Polynomial ℝ)) (q : MvPolynomial (Fin n) ℝ)
    {D : ℕ} (hP : ∀ t : ℂ, (specializePolynomial t
      (map (Polynomial.mapRingHom Complex.ofRealHom) P)).totalDegree ≤ D)
    (hq : q.totalDegree ≤ D) (t s : ℂ) (i : Fin n) :
    (specializePolynomial s
      (specializeInnerParameter t (nestedGradientLine P q i))).totalDegree ≤ D - 1 := by
  rw [specializeBoth_nestedGradientLine]
  have hq' : (map Complex.ofRealHom q).totalDegree ≤ D :=
    (Finset.sup_mono (support_map_subset Complex.ofRealHom q)).trans hq
  have hLine := specializePolynomial_line_degree_le (hP t) hq' s
  exact (pderiv_totalDegree_lt _ _).trans
    (Nat.sub_le_sub_right hLine 1)

private theorem nestedGradientAt_one
    (P : MvPolynomial (Fin n) (Polynomial ℝ)) (q : MvPolynomial (Fin n) ℝ) (t : ℂ) (i : Fin n) :
    specializePolynomial 1 (specializeInnerParameter t (nestedGradientLine P q i)) =
      map Complex.ofRealHom (pderiv i q) := by
  rw [specializeBoth_nestedGradientLine, specializePolynomial_line_one, pderiv_map]

/-- The negative even pure-power perturbation has a nonzero nested resultant. -/
theorem symbolicResultant_gradientLine_ne_zero (P : MvPolynomial (Fin n) (Polynomial ℝ))
    {D : ℕ} (hD : 1 < D) :
    symbolicResultant (nestedGradientLine P (negativePurePowers D)) (D - 1) ≠ 0 := by
  let F := nestedGradientLine P (negativePurePowers D)
  let h := (Polynomial.evalRingHom (1 : ℂ)).comp
    (Polynomial.mapRingHom (Polynomial.evalRingHom (1 : ℂ)))
  have hF (i : Fin n) : map h (F i) = C (-(D : ℂ)) * X i ^ (D - 1) := by
    rw [← map_map]
    change specializePolynomial 1 (specializeInnerParameter 1 (F i)) = _
    rw [nestedGradientAt_one, pderiv_negativePurePowers]
    simp only [map_mul, map_pow, map_X, map_neg, map_natCast]
  intro hz
  have hh := congrArg (map h) hz
  rw [map_symbolicResultant, map_zero] at hh
  change symbolicResultant (fun i => map h (F i)) (D - 1) = 0 at hh
  simp_rw [hF] at hh
  have hD₀ : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn := affineResultant_scaled_diagonal_ne_zero (n := n) (D - 1) (fun _ => -(D : ℂ))
    (fun _ => neg_ne_zero.mpr hD₀)
  exact hn (by rw [← aeval_symbolicResultant, hh, map_zero])

end PolynomialSystems
