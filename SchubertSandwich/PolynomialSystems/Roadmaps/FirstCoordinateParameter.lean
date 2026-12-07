import SchubertSandwich.PolynomialSystems.Roadmaps.FixedCoordinates
import SchubertSandwich.PolynomialSystems.Elimination.CoefficientDegrees

/-! # Treating one coordinate as a polynomial coefficient parameter -/

namespace PolynomialSystems

open MvPolynomial Finset

variable {K E : Type*} [Field K] [Field E] {n : ℕ}

private noncomputable def parameterizedCoordinates (n : ℕ) :
    Fin (n + 1) → MvPolynomial (Fin n) (Polynomial K) :=
  Fin.cons (C Polynomial.X) X

/-- Move the first coordinate into the univariate coefficient ring. -/
noncomputable def firstCoordinateAsParameter :
    MvPolynomial (Fin (n + 1)) K →+* MvPolynomial (Fin n) (Polynomial K) :=
  eval₂Hom (C.comp Polynomial.C) (parameterizedCoordinates n)

/-- Specializing the coefficient parameter assigns the first coordinate
and transports the coefficients to the evaluation field. -/
theorem eval₂_firstCoordinateAsParameter (f : K →+* E) (t : E) (x : Fin n → E)
    (p : MvPolynomial (Fin (n + 1)) K) :
    eval₂Hom (Polynomial.eval₂RingHom f t) x (firstCoordinateAsParameter p) =
      eval₂Hom f (Fin.cons t x) p := by
  let g := eval₂Hom (Polynomial.eval₂RingHom f t) x
  change (g.comp firstCoordinateAsParameter) p = _
  rw [firstCoordinateAsParameter, comp_eval₂Hom]
  have hC : g.comp (C.comp Polynomial.C) = f := by
    ext z
    simp only [RingHom.comp_apply, g, eval₂Hom_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
  have hX : (fun i => g (parameterizedCoordinates n i)) = Fin.cons t x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [parameterizedCoordinates, Fin.cons_zero, g, eval₂Hom_C,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    · simp only [parameterizedCoordinates, Fin.cons_succ, g, eval₂Hom_X']
  rw [hC, hX]

/-- The coefficient parameter specializes to the first coordinate. -/
theorem eval_firstCoordinateAsParameter (t : K) (x : Fin n → K)
    (p : MvPolynomial (Fin (n + 1)) K) :
    eval₂Hom (Polynomial.evalRingHom t) x (firstCoordinateAsParameter p) =
      eval (Fin.cons t x) p :=
  eval₂_firstCoordinateAsParameter (RingHom.id K) t x p

/-- Fixing the first coordinate of a polynomial commutes with extension
of all coefficients. -/
theorem map_firstParameter_specialize (f : K →+* E) (t : K)
    (p : MvPolynomial (Fin (n + 1)) K) :
    MvPolynomial.map (Polynomial.evalRingHom (f t)) (firstCoordinateAsParameter (MvPolynomial.map
      f p)) =
      MvPolynomial.map f (MvPolynomial.map (Polynomial.evalRingHom t)
        (firstCoordinateAsParameter p)) := by
  let L : MvPolynomial (Fin (n + 1)) K →+* MvPolynomial (Fin n) E :=
    (MvPolynomial.map (Polynomial.evalRingHom (f t))).comp
    (firstCoordinateAsParameter.comp (MvPolynomial.map f))
  let R : MvPolynomial (Fin (n + 1)) K →+* MvPolynomial (Fin n) E :=
    (MvPolynomial.map f).comp ((MvPolynomial.map (Polynomial.evalRingHom t)).comp
      firstCoordinateAsParameter)
  change L p = R p
  suffices h : L = R from RingHom.congr_fun h p
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [L, R, RingHom.comp_apply, firstCoordinateAsParameter, map_C, eval₂Hom_C,
      Polynomial.coe_evalRingHom, Polynomial.eval_C]
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [L, R, RingHom.comp_apply, firstCoordinateAsParameter, map_X, eval₂Hom_X',
        parameterizedCoordinates, Fin.cons_zero, map_C, Polynomial.coe_evalRingHom,
          Polynomial.eval_X]
    · simp only [L, R, RingHom.comp_apply, firstCoordinateAsParameter, map_X, eval₂Hom_X',
        parameterizedCoordinates, Fin.cons_succ]

/-- Moving one coordinate to the coefficient ring does not raise the
total degree in the remaining coordinate variables. -/
theorem totalDegree_firstParameter_le (p : MvPolynomial (Fin (n + 1)) K) :
    (firstCoordinateAsParameter p).totalDegree ≤ p.totalDegree := by
  have h : firstCoordinateAsParameter p =
      aeval (parameterizedCoordinates n) (MvPolynomial.map Polynomial.C p) := by
    change _ = eval₂Hom C (parameterizedCoordinates n) (MvPolynomial.map Polynomial.C p)
    rw [eval₂Hom_map_hom]
    rfl
  rw [h]
  have hvars (i : Fin (n + 1)) : (parameterizedCoordinates (K := K) n i).totalDegree ≤ 1 :=
    Fin.cases (by simp [parameterizedCoordinates]) (fun j => by simp [parameterizedCoordinates]) i
  apply (totalDegree_aeval_le_of_linear_degree _ hvars _).trans
  classical
  unfold totalDegree
  exact Finset.sup_mono (MvPolynomial.support_map_subset _ _)

/-- Every coefficient parameter polynomial has degree at most the
original total degree. -/
theorem firstParameter_coeffDegreeBound (p : MvPolynomial (Fin (n + 1)) K) :
    HasCoefficientDegreeBound (firstCoordinateAsParameter p) p.totalDegree := by
  classical
  have hvars (i : Fin (n + 1)) : HasCoefficientDegreeBound (parameterizedCoordinates (K :=
    K) n i) 1 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [parameterizedCoordinates, Fin.cons_zero]
      exact HasCoefficientDegreeBound.C _ (by simp)
    · rw [parameterizedCoordinates, Fin.cons_succ]
      exact (HasCoefficientDegreeBound.X _).mono (by omega)
  conv in firstCoordinateAsParameter p => rw [p.as_sum]
  simp only [map_sum]
  apply HasCoefficientDegreeBound.sum
  intro e he
  rw [firstCoordinateAsParameter, eval₂Hom_monomial]
  have hC := HasCoefficientDegreeBound.C (σ := Fin n) (Polynomial.C (p.coeff e)) (a := 0) (by simp)
  have hprod :
      HasCoefficientDegreeBound (e.prod (fun i j => parameterizedCoordinates (K := K) n i ^ j))
        e.degree := by
    unfold Finsupp.prod
    change HasCoefficientDegreeBound _ (∑ i ∈ e.support, e i)
    exact HasCoefficientDegreeBound.prod _ _ (fun i => e i)
      (fun i _ => by simpa only [one_mul, mul_one] using (hvars i).pow (e i))
  exact (hC.mul hprod).mono (by
    simpa only [zero_add, Finsupp.degree_apply, Finsupp.sum] using le_totalDegree he)

end PolynomialSystems
