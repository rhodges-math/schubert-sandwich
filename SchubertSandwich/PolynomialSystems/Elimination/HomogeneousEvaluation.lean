import SchubertSandwich.PolynomialSystems.Elimination.ProjectiveIdeal
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! # Evaluating finite homogeneous coefficient arrays -/

namespace PolynomialSystems

open MvPolynomial

/-- Monomials of one exact total degree. -/
abbrev HomogeneousExponent (σ : Type*) (M : ℕ) := {e : σ →₀ ℕ // e.degree = M}

/-- All monomials in a fixed graded piece form a finite type. -/
noncomputable instance {σ : Type*} [Fintype σ] (M : ℕ) : Fintype (HomogeneousExponent σ M) :=
  Fintype.ofInjective (fun e : HomogeneousExponent σ M => (⟨e.val, by
    have h := e.property.le
    rw [Finsupp.degree_eq_sum] at h
    change e.val.sum (fun _ v => v) ≤ M
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)]⟩ : TruncatedExponent σ M))
    (fun _ _ h => Subtype.ext (congrArg (fun k : TruncatedExponent σ M => k.val) h))

variable {K σ : Type*} [CommSemiring K] [Fintype σ]

/-- Expansion of the polynomial from the coefficients of its homogeneous degree. -/
theorem sum_homogeneous_monomials_eq {p : MvPolynomial σ K} {M : ℕ} (hp : p.IsHomogeneous M) :
    (∑ e : HomogeneousExponent σ M, monomial e.val (p.coeff e.val)) = p := by
  classical
  ext e
  rw [coeff_sum]
  by_cases he : e.degree = M
  · rw [Finset.sum_eq_single (⟨e, he⟩ : HomogeneousExponent σ M)]
    · simp
    · intro a _ ha
      have hab : a.val ≠ e := fun h => ha (Subtype.ext h)
      simp [coeff_monomial, hab]
    · simp
  · have hzero : p.coeff e = 0 := by
      by_contra hcoeff
      apply he
      rw [Finsupp.degree_eq_weight_one]
      change (Finsupp.weight (1 : σ → ℕ)) e = M
      exact hp hcoeff
    rw [hzero]
    exact Finset.sum_eq_zero fun a _ => by
      have hab : a.val ≠ e := fun h => he (h ▸ a.property)
      simp [coeff_monomial, hab]

/-- Evaluate at a point by dotting the homogeneous coefficients with monomial values. -/
theorem eval_sum_homogeneous_monomials {p : MvPolynomial σ K} {M : ℕ}
    (hp : p.IsHomogeneous M) (x : σ → K) :
    (∑ e : HomogeneousExponent σ M, p.coeff e.val * aeval x (monomial e.val (1 : K))) = aeval x p
      := by
  have he := congrArg (fun r : MvPolynomial σ K => aeval x r) (sum_homogeneous_monomials_eq hp)
  simpa [map_sum, aeval_monomial] using he

end PolynomialSystems
