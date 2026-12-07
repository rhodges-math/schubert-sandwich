import SchubertSandwich.PolynomialSystems.Elimination.AffineInfinity
import SchubertSandwich.PolynomialSystems.Elimination.JacobianHomogeneous
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Generic simplicity of the roots of an affine polynomial family -/

namespace PolynomialSystems

open MvPolynomial

variable {σ : Type*} [Fintype σ]

/-- Evaluating a homogenized Jacobian in a nonzero chart denominator scales the affine
Jacobian determinant by the corresponding homogeneous power. -/
theorem aeval_homogeneousJacobian_divide [DecidableEq σ]
    (f : σ → MvPolynomial σ ℂ) (d : ℕ) (hf : ∀ i, (f i).totalDegree ≤ d)
    (v : Option σ → ℂ) (hv : v none ≠ 0) :
    aeval v (homogeneousJacobian f d) = v none ^ (Fintype.card σ * (d - 1)) *
      (systemJacobian f (fun i => v (some i) / v none)).det := by
  conv_lhs => rw [projectiveLift_affine_eq v hv]
  rw [aeval_homogeneous_scale (homogeneousJacobian_isHomogeneous _ _),
    aeval_homogeneousJacobian_affine _ _ hf]
  rfl

/-- A polynomial family that is simple and has no zeros at infinity at one parameter
has only simple affine roots away from the zeros of a nonzero polynomial. -/
theorem exists_singular_exception_polynomial (F : σ → MvPolynomial σ (Polynomial ℂ))
    (d : ℕ) (hF : ∀ t i, (specializePolynomial t (F i)).totalDegree ≤ d) (base : ℂ)
    (hinfinity : ∀ v : Option σ → ℂ, v none = 0 →
      (∀ i, aeval v (homogenizeAt d (specializePolynomial base (F i))) = 0) → v = 0)
    (hsimple : ∀ x : σ → ℂ, (∀ i, aeval x (specializePolynomial base (F i)) = 0) →
      IsSimpleRoot (fun i => specializePolynomial base (F i)) x) :
    ∃ q : Polynomial ℂ, q.eval base = 1 ∧ ∀ t, q.eval t ≠ 0 → ∀ x : σ → ℂ,
      (∀ i, aeval x (specializePolynomial t (F i)) = 0) →
      IsSimpleRoot (fun i => specializePolynomial t (F i)) x := by
  classical
  let G : Option σ → MvPolynomial (Option σ) (Polynomial ℂ) := fun i =>
    i.elim (homogeneousJacobian F d) (fun j => homogenizeAt d (F j))
  let degrees : Option σ → ℕ := fun i => i.elim (Fintype.card σ * (d - 1)) (fun _ => d)
  have hsome (t : ℂ) (i : σ) : specializePolynomial t (G (some i)) =
      homogenizeAt d (specializePolynomial t (F i)) := map_homogenizeAt _ _ _
  have hnone (t : ℂ) : specializePolynomial t (G none) =
      homogeneousJacobian (fun i => specializePolynomial t (F i)) d :=
    map_homogeneousJacobian _ _ _
  have hhom (t : ℂ) (i : Option σ) : (specializePolynomial t (G i)).IsHomogeneous (degrees i) := by
    cases i with
    | none => rw [hnone]; exact homogeneousJacobian_isHomogeneous _ _
    | some i => rw [hsome]; exact homogenizeAt_isHomogeneous _ _
  have hzero : MvPolynomial.zeroLocus ℂ
      (Ideal.span (Set.range (fun i => specializePolynomial base (G i)))) ⊆
      ({0} : Set (Option σ → ℂ)) := by
    intro v hv
    apply Set.mem_singleton_iff.mpr
    have hG (i : Option σ) : aeval v (specializePolynomial base (G i)) = 0 :=
      hv _ (Ideal.subset_span (Set.mem_range_self i))
    have hFv (i : σ) : aeval v (homogenizeAt d (specializePolynomial base (F i))) = 0 :=
      hsome base i ▸ hG (some i)
    by_cases hdenom : v none = 0
    · exact hinfinity v hdenom hFv
    · have hroot (i : σ) :
          aeval (fun j => v (some j) / v none) (specializePolynomial base (F i)) = 0 :=
        (aeval_homogenizeAt_eq_zero_iff _ (hF base i) v hdenom).mp (hFv i)
      have hdet := (hsimple _ hroot).2
      have hJ := hG none
      rw [hnone, aeval_homogeneousJacobian_divide _ d (hF base) _ hdenom] at hJ
      exact ((mul_ne_zero (pow_ne_zero _ hdenom) hdet) hJ).elim
  obtain ⟨q, hq, hgood⟩ := exists_projective_exception_polynomial G degrees hhom base hzero
  refine ⟨q, hq, fun t ht x hx => ⟨hx, ?_⟩⟩
  intro hsingular
  have hv : projectiveLift (1 : ℂ) x = 0 := hgood t ht _ (fun i => by
    cases i with
    | none =>
      rw [hnone, aeval_homogeneousJacobian_affine _ _ (hF t)]
      exact hsingular
    | some i => rw [hsome, aeval_homogenizeAt_affine _ (hF t i), hx i])
  exact one_ne_zero (congrFun hv none)

end PolynomialSystems
