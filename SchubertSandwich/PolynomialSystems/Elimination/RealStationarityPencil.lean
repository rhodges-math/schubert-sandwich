import SchubertSandwich.PolynomialSystems.Elimination.FiniteStationarityPencil
import SchubertSandwich.PolynomialSystems.Elimination.DeformedStationarityLine
import SchubertSandwich.PolynomialSystems.Elimination.StationarityZero
import SchubertSandwich.PolynomialSystems.Elimination.RealCriticalLimits
import SchubertSandwich.PolynomialSystems.Elimination.OverdeterminedMomentPencil

/-! # Generic finiteness of the real stationarity zeros -/

namespace PolynomialSystems

open MvPolynomial Matrix Set
open scoped Classical

variable {ι : Type*} {n d : ℕ}

/-- Real and complex evaluation of a constraint pencil agree under coefficient
embedding. -/
theorem complexSpecialization_constraintLine
    (g : MvPolynomial (Fin n) ℝ) (a : ℝ) (d : ℕ) (t : ℝ) :
    specializePolynomial (t : ℂ)
      (polynomialLine (map Complex.ofRealHom g) (diagonalMomentConstraint d (a : ℂ))) =
      map Complex.ofRealHom (specializePolynomial t (polynomialLine g (diagonalMomentConstraint d
        a))) := by
  rw [specializePolynomial_line, specializePolynomial_line]
  simp only [map_add, map_sub, map_mul, map_C, map_diagonalMomentConstraint,
    Complex.ofRealHom_eq_coe]

/-- For the diagonal objective, all real zeros of the stationarity equation are
isolated away from a finite set of feasibility parameters. -/
theorem exists_finite_deformedStationarity_zeros (hn : 0 < n) (hd : 1 < d)
    (g : ι → MvPolynomial (Fin n) ℝ) (D : Finset ι) (hg : ∀ i ∈ D, (g i).totalDegree ≤ d)
    (a : Option ι → ℝ) (ha : ∀ i, 0 < a i) (haInj : Function.Injective a) :
    ∃ bad : Set ℂ, bad.Finite ∧ ∀ t : ℝ, (t : ℂ) ∉ bad →
      {x : Fin n → ℝ | aeval x (specializePolynomial t (deformedStationarityLine
        (diagonalMomentConstraint d (a none)) g (a ∘ some) d D)) = 0}.Finite := by
  let J := {i // i ∈ D}
  let a' : Option J → ℝ := fun j => a (j.map Subtype.val)
  have ha' : ∀ j, 0 < a' j := fun j => ha _
  have haInj' : Function.Injective a' := fun i j h =>
    Option.map_injective Subtype.val_injective (haInj h)
  let f : MvPolynomial (Fin n) ℝ := diagonalMomentConstraint d (a none)
  let G : Option J → MvPolynomial (Fin n) (Polynomial ℂ) := fun j =>
    j.elim (map Polynomial.C (diagonalMomentConstraint d (a none : ℂ))) (fun i =>
      polynomialLine (map Complex.ofRealHom (g i.val)) (diagonalMomentConstraint d (a (some i.val)
        : ℂ)))
  have hdegree (t : ℂ) (j : Option J) : (specializePolynomial t (G j)).totalDegree ≤ d := by
    cases j with
    | none =>
      change (specializePolynomial t (map Polynomial.C _)).totalDegree ≤ d
      rw [specializePolynomial_const]
      exact diagonalMomentConstraint_degree_le _ _
    | some i =>
      apply specializePolynomial_line_degree_le _ (diagonalMomentConstraint_degree_le _ _) t
      exact (Finset.sup_mono (support_map_subset _ _)).trans (hg i.val i.property)
  have hbase (j : Option J) : specializePolynomial 1 (G j) = diagonalMomentConstraint d (a' j : ℂ)
    := by
    cases j with
    | none => exact specializePolynomial_const _ _
    | some i => exact specializePolynomial_line_one _ _
  obtain ⟨p, hp, hfinite⟩ := exists_finite_activeStationarity_pencil hn hd a' ha' haInj' G hdegree
    hbase
  have hp₀ : p ≠ 0 := fun h => one_ne_zero (by simpa only [h, Polynomial.eval_zero] using hp.symm)
  refine ⟨{t : ℂ | p.IsRoot t}, Polynomial.finite_setOfPred_isRoot hp₀, fun t ht => ?_⟩
  let v := fun i => specializePolynomial t (polynomialLine (g i) (diagonalMomentConstraint d (a
    (some i))))
  have hG (j : Option J) : specializePolynomial (t : ℂ) (G j) =
      map Complex.ofRealHom (j.elim f (fun i => v i.val)) := by
    cases j with
    | none =>
      change specializePolynomial (t : ℂ) (map Polynomial.C _) = map Complex.ofRealHom f
      rw [specializePolynomial_const, show f = diagonalMomentConstraint d (a none) from rfl,
        map_diagonalMomentConstraint]
      rfl
    | some i => exact complexSpecialization_constraintLine (g i.val) _ d t
  let cast := fun (x : Fin n → ℝ) j => (x j : ℂ)
  have hcast : Function.Injective cast := fun x y h =>
    funext fun j => Complex.ofReal_injective (congrFun h j)
  apply ((hfinite (t : ℂ) ht).preimage hcast.injOn).subset
  intro x hx
  change aeval x (specializePolynomial t (deformedStationarityLine f g (a ∘ some) d D)) = 0 at hx
  rw [specializePoly_stationarityLine] at hx
  have hz : aeval x (stationarityPolynomial f v D) = 0 := hx
  obtain ⟨hzC, hzM⟩ := stationarityPolynomial_zero_spec f v D x hz
  change (∀ i : J, aeval (cast x) (specializePolynomial (t : ℂ) (G (some i))) = 0) ∧ _
  refine ⟨fun i => ?_, fun c => ?_⟩
  · rw [hG, aeval_real_to_complex]
    exact_mod_cast hzC i.val i.property
  · let M := (activeGradientMatrix f v D x).submatrix id c
    let N : Matrix (Option J) (Option J) (MvPolynomial (Fin n) ℂ) :=
      Matrix.of fun i j => pderiv (c j) (specializePolynomial (t : ℂ) (G i))
    have hN : N.map (aeval (cast x)) = M.map Complex.ofRealHom := by
      apply Matrix.ext
      intro i j
      change aeval (cast x) (pderiv (c j) (specializePolynomial (t : ℂ) (G i))) =
        (aeval x (pderiv (c j) (i.elim f (fun l => v l.val))) : ℂ)
      rw [hG, pderiv_map, aeval_real_to_complex]
    rw [gradientMinor_eq_det]
    let φ : MvPolynomial (Fin n) ℂ →+* ℂ := (aeval (cast x)).toRingHom
    change φ N.det = 0
    have hm : M.det = 0 := hzM c
    calc
      φ N.det = (N.map φ).det := RingHom.map_det φ N
      _ = (M.map Complex.ofRealHom).det := congrArg Matrix.det hN
      _ = Complex.ofRealHom M.det := (RingHom.map_det Complex.ofRealHom M).symm
      _ = 0 := by rw [hm, map_zero]

/-- More active equations than variables cannot vanish together at a generic
real feasibility parameter. -/
theorem exists_no_overdetermined_deformed_zeros (hd : 0 < d)
    (g : ι → MvPolynomial (Fin n) ℝ) (D : Finset ι) (hg : ∀ i ∈ D, (g i).totalDegree ≤ d)
    (a : ι → ℝ) (ha : ∀ i, 0 < a i) (haInj : Function.Injective a) (hcard : n < D.card) :
    ∃ bad : Set ℂ, bad.Finite ∧ ∀ t : ℝ, (t : ℂ) ∉ bad →
      ¬∃ x : Fin n → ℝ, ∀ i ∈ D,
        aeval x (specializePolynomial t (polynomialLine (g i) (diagonalMomentConstraint d (a i))))
          = 0 := by
  let J := {i // i ∈ D}
  let a' : J → ℝ := fun i => a i.val
  let F : J → MvPolynomial (Fin n) (Polynomial ℂ) := fun i =>
    polynomialLine (map Complex.ofRealHom (g i.val)) (diagonalMomentConstraint d (a i.val : ℂ))
  have hDegree (t : ℂ) (i : J) : (specializePolynomial t (F i)).totalDegree ≤ d := by
    have hG : (map Complex.ofRealHom (g i.val)).totalDegree ≤ d :=
      (Finset.sup_mono (support_map_subset _ _)).trans (hg i.val i.property)
    exact specializePolynomial_line_degree_le hG (diagonalMomentConstraint_degree_le _ _) t
  have hBase (i : J) : specializePolynomial 1 (F i) = diagonalMomentConstraint d (a' i : ℂ) :=
    specializePolynomial_line_one _ _
  have hJ : n < Fintype.card J := by simpa only [J, Fintype.card_coe] using hcard
  obtain ⟨bad, hb, hNo⟩ := exists_no_overdetermined_moment_zeros hd a' (fun j => ha j.val)
    (haInj.comp Subtype.val_injective) hJ F hDegree hBase
  refine ⟨bad, hb, fun t ht ⟨x, hx⟩ => hNo (t : ℂ) ht ⟨fun j => (x j : ℂ), fun i => ?_⟩⟩
  change aeval (fun j => (x j : ℂ)) (specializePolynomial (t : ℂ)
    (polynomialLine (map Complex.ofRealHom (g i.val)) (diagonalMomentConstraint d (a i.val : ℂ))))
      = 0
  rw [complexSpecialization_constraintLine, aeval_real_to_complex, hx i.val i.property,
    Complex.ofReal_zero]

end PolynomialSystems
