import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import SchubertSandwich.PolynomialSystems.Roadmaps.ParametricPolynomialReduction

/-! # Uniform eliminants from monic power relations -/

namespace PolynomialSystems

open Finset Matrix MvPolynomial
open scoped Classical

universe u

variable {K : Type u} {σ : Type*} [Field K] [Fintype σ]

/-- The coefficient-parameter degree of a characteristic polynomial
is at most the matrix size times the maximum entry degree. -/
theorem natDegree_swapped_charpoly_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι (Polynomial K)) {b : ℕ} (hM : ∀ i j, (M i j).natDegree ≤ b) :
    (Polynomial.Bivariate.swap M.charpoly).natDegree ≤ Fintype.card ι * b := by
  have hentry (i j : ι) : (Polynomial.Bivariate.swap (M.charmatrix i j)).natDegree ≤ b := by
    by_cases hij : i = j
    · subst j
      rw [charmatrix_apply_eq, map_sub, Polynomial.Bivariate.swap_Y, Polynomial.Bivariate.swap_C]
      exact (Polynomial.natDegree_sub_le _ _).trans
        (max_le (by simp) (Polynomial.natDegree_map_le.trans (hM i i)))
    · rw [charmatrix_apply_ne _ _ _ hij, map_neg, Polynomial.natDegree_neg,
        Polynomial.Bivariate.swap_C]
      exact Polynomial.natDegree_map_le.trans (hM i j)
  let s := (Polynomial.Bivariate.swap (R := K)).toRingEquiv.toRingHom
  change (s M.charmatrix.det).natDegree ≤ _
  rw [RingHom.map_det, Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro perm _
  refine (Polynomial.natDegree_smul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  change (∑ j, (Polynomial.Bivariate.swap (M.charmatrix (perm j) j)).natDegree) ≤ _
  simpa using sum_le_sum (fun j (_ : j ∈ univ) => hentry (perm j) j)

/-- The finitely supported exponent vector of a bounded monomial. -/
noncomputable def powerBasisExponent {D : σ → ℕ} (j : (i : σ) → Fin (D i)) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (j i).val)

/-- The evaluation vector of all monomials bounded by the listed powers. -/
noncomputable def powerEvaluationVector {A : Type*} [CommRing A] {D : σ → ℕ}
    (x : σ → A) (j : (i : σ) → Fin (D i)) : A :=
  MvPolynomial.eval x (monomial (powerBasisExponent j) 1)

/-- Reduction of the bounded monomials gives a uniform multiplication
matrix, including evaluations in extension rings of the coefficient ring. -/
theorem exists_powerRelationMatrix (I : Ideal (MvPolynomial σ (Polynomial K)))
    {D : σ → ℕ} {L B V : ℕ} (tails : σ → MvPolynomial σ (Polynomial K))
    (htails : ∀ i, (tails i).totalDegree < D i)
    (hcoeff : ∀ i e, ((tails i).coeff e).natDegree ≤ L)
    (hmem : ∀ i, X i ^ D i + tails i ∈ I)
    (value : MvPolynomial σ (Polynomial K)) (hvalue : value.totalDegree ≤ V)
    (hvalueCoeff : HasCoefficientDegreeBound value B) :
    let J := (i : σ) → Fin (D i)
    ∃ M : Matrix J J (Polynomial K),
      (∀ j k, (M j k).natDegree ≤ B + L * (V + ∑ i : σ, (D i - 1))) ∧
      (∀ j : J, value * monomial (powerBasisExponent j) 1 -
        ∑ k : J, monomial (powerBasisExponent k) (M j k) ∈ I) ∧
      ∀ (A : Type u) [CommRing A] (f : Polynomial K →+* A) (x : σ → A),
        I ≤ RingHom.ker (eval₂Hom f x) →
        M.map f *ᵥ (powerEvaluationVector x) =
          fun j => eval₂Hom f x value * powerEvaluationVector x j := by
  classical
  let J := (i : σ) → Fin (D i)
  let exponent (j : J) : σ →₀ ℕ := powerBasisExponent j
  have hexp (j : J) (i : σ) : exponent j i = (j i).val := rfl
  have hInjective : Function.Injective exponent := by
    intro j k he
    funext i
    apply Fin.ext
    exact DFunLike.congr_fun he i
  let p (j : J) := value * monomial (exponent j) 1
  have hpCoeff (j : J) : HasCoefficientDegreeBound (p j) B := by
    simpa only [Nat.add_zero] using hvalueCoeff.mul
      (HasCoefficientDegreeBound.monomial (exponent j) (1 : Polynomial K) (a := 0) (by simp))
  choose normal hsupport hnormCoeff hnormMem using
    fun j => exists_parameterNormalForm_of_polynomial I tails htails hcoeff hmem (p j) (hpCoeff j)
  let M : Matrix J J (Polynomial K) := Matrix.of fun j k => (normal j).coeff (exponent k)
  have hdeg (j : J) : (p j).totalDegree ≤ V + ∑ i : σ, (D i - 1) := by
    refine (totalDegree_mul _ _).trans (add_le_add hvalue ((totalDegree_monomial_le _ _).trans ?_))
    change (exponent j).degree ≤ _
    rw [Finsupp.degree_eq_sum]
    exact sum_le_sum fun i _ => by rw [hexp]; exact Nat.le_sub_one_of_lt (j i).isLt
  have hM (j k : J) : (M j k).natDegree ≤ B + L * (V + ∑ i : σ, (D i - 1)) :=
    (hnormCoeff j (exponent k)).trans (Nat.add_le_add_left (Nat.mul_le_mul_left L (hdeg j)) B)
  have hdecomp (j : J) : normal j = ∑ k, monomial (exponent k) (M j k) := by
    apply MvPolynomial.ext
    intro f
    rw [coeff_sum]
    by_cases hf : ∀ i, f i < D i
    · let u : J := fun i => ⟨f i, hf i⟩
      have he : exponent u = f := by ext i; rfl
      symm
      rw [Finset.sum_eq_single u]
      · rw [coeff_monomial, ite_eq_left he]
        exact congrArg ((normal j).coeff) he
      · intro k _ hk
        rw [coeff_monomial, ite_eq_right (fun h => hk (hInjective (h.trans he.symm)))]
      · simp
    · have hz : (normal j).coeff f = 0 := notMem_support_iff.mp fun hs => hf (hsupport j f hs)
      rw [hz]
      symm
      apply Finset.sum_eq_zero
      intro k _
      rw [coeff_monomial]
      refine ite_eq_right fun he => hf fun i => ?_
      rw [← he, hexp]
      exact (k i).isLt
  refine ⟨M, hM, ?_, fun A _ f x hzero => ?_⟩
  · intro j
    exact (hdecomp j) ▸ hnormMem j
  let F := eval₂Hom f x
  let v := powerEvaluationVector (D := D) x
  have hvec (j : J) : F (monomial (exponent j) 1) = v j := by
    simp only [v, exponent, powerEvaluationVector, F, eval₂Hom_monomial, eval_monomial,
      map_one]
  have hmul (j : J) : F (normal j) = F value * v j := by
    have h := RingHom.mem_ker.mp (hzero (hnormMem j))
    change F (p j - normal j) = 0 at h
    rw [map_sub, sub_eq_zero] at h
    rw [← h]
    change F (value * monomial (exponent j) 1) = _
    rw [map_mul, hvec]
  funext j
  have h := congrArg F (hdecomp j)
  rw [hmul, map_sum] at h
  change (∑ k, f (M j k) * v k) = F value * v j
  rw [h]
  apply Finset.sum_congr rfl
  intro k _
  calc
    f (M j k) * v k = F (C (M j k) * monomial (exponent k) 1) := by
      rw [map_mul, eval₂Hom_C, hvec]
    _ = F (monomial (exponent k) (M j k)) := by rw [C_mul_monomial, mul_one]

omit [Field K] in
/-- The evaluation vector has a unit entry at the constant monomial. -/
theorem powerEvaluationVector_constant {A : Type*} [CommRing A] {D : σ → ℕ} (hD : ∀ i, 0 < D i)
    (x : σ → A) :
    powerEvaluationVector x (fun i => (⟨0, hD i⟩ : Fin (D i))) = 1 := by
  let o (i : σ) : Fin (D i) := ⟨0, hD i⟩
  have h : powerBasisExponent o = 0 := by ext i; rfl
  change powerEvaluationVector x o = _
  simp [powerEvaluationVector, h]

omit [Field K] in
/-- A matrix eigenvector with a unit entry gives a characteristic root
over any commutative ring. -/
theorem charpoly_eval_eq_zero_of_mulVec_eq
    {A J : Type*} [CommRing A] [Fintype J] [DecidableEq J]
    (M : Matrix J J A) (v : J → A) (j₀ : J) (hv : v j₀ = 1) (μ : A)
    (heigen : M *ᵥ v = fun j => μ * v j) : M.charpoly.eval μ = 0 := by
  let T := Matrix.scalar J μ - M
  have ht : T *ᵥ v = 0 := by
    change (Matrix.scalar J μ - M) *ᵥ v = 0
    rw [Matrix.sub_mulVec, heigen]
    funext j
    rw [Pi.sub_apply, Pi.zero_apply, Matrix.scalar_apply, Matrix.mulVec_diagonal]
    exact sub_self _
  have htz : (T.adjugate * T) *ᵥ v = 0 := by
    rw [← Matrix.mulVec_mulVec, ht, Matrix.mulVec_zero]
  rw [Matrix.adjugate_mul] at htz
  have h := congrFun htz j₀
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, hv,
    mul_one, Pi.zero_apply] at h
  rw [Matrix.eval_charpoly]
  exact h

/-- A polynomial value on any solution of the listed power relations is
a root of one monic bivariate eliminant with bounds uniform in the parameter. -/
theorem exists_powerRelationEliminant (I : Ideal (MvPolynomial σ (Polynomial K)))
    {D : σ → ℕ} {L B V : ℕ} (hD : ∀ i, 0 < D i) (tails : σ → MvPolynomial σ (Polynomial K))
    (htails : ∀ i, (tails i).totalDegree < D i)
    (hcoeff : ∀ i e, ((tails i).coeff e).natDegree ≤ L)
    (hmem : ∀ i, X i ^ D i + tails i ∈ I)
    (value : MvPolynomial σ (Polynomial K)) (hvalue : value.totalDegree ≤ V)
    (hvalueCoeff : HasCoefficientDegreeBound value B) :
    let N := ∏ i : σ, D i
    ∃ p : Polynomial (Polynomial K),
      p.Monic ∧ p.natDegree = N ∧
      (Polynomial.Bivariate.swap p).natDegree ≤ N * (B + L * (V + ∑ i : σ, (D i - 1))) ∧
      ∀ (t : K) (x : σ → K),
        I ≤ RingHom.ker (eval₂Hom (Polynomial.evalRingHom t) x) →
        (p.map (Polynomial.evalRingHom t)).IsRoot (eval₂Hom (Polynomial.evalRingHom t)
          x value) := by
  classical
  let J := (i : σ) → Fin (D i)
  let N := ∏ i : σ, D i
  have hJ : Fintype.card ((i : σ) → Fin (D i)) = N := by simp [N, Fintype.card_pi]
  obtain ⟨M, hM, -, hrelation⟩ := exists_powerRelationMatrix I tails htails hcoeff hmem value hvalue
    hvalueCoeff
  refine ⟨M.charpoly, M.charpoly_monic, M.charpoly_natDegree_eq_dim.trans hJ, ?_, ?_⟩
  · simpa only [hJ] using natDegree_swapped_charpoly_le M hM
  · intro t x hzero
    let f := Polynomial.evalRingHom t
    let F := eval₂Hom f x
    let v := powerEvaluationVector (D := D) x
    have hvec : M.map f *ᵥ v = fun j => F value * v j := hrelation K f x hzero
    rw [Polynomial.IsRoot, ← Matrix.charpoly_map]
    exact charpoly_eval_eq_zero_of_mulVec_eq (M.map f) v _ (powerEvaluationVector_constant hD x)
      (F value) hvec

end PolynomialSystems
