import SchubertSandwich.RealAlgebraicSets.Roadmaps.ResidualBlockVectors
import SchubertSandwich.RealAlgebraicSets.Roadmaps.RegularTangentField
import SchubertSandwich.RealAlgebraicSets.Roadmaps.PolynomialGradients
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.MetricSpace.Pseudo.Pi

/-! # Local persistence of simple roots of real polynomial systems -/

namespace PolynomialSystems

open Finset Set MvPolynomial Matrix RealAlgebraicSets
open scoped Topology

variable {p n : ℕ}

/-- Keep the parameter coordinates and replace the state coordinates
with polynomial residuals. -/
noncomputable def polynomialResidual (P : Fin n → MvPolynomial (Fin (p + n)) ℝ)
    (z : Fin (p + n) → ℝ) : Fin (p + n) → ℝ :=
  prependVector (z ∘ originalIndex p n) n (fun i => eval z (P i))

private theorem contDiff_polynomialResidual (P : Fin n → MvPolynomial (Fin (p + n)) ℝ) :
    ContDiff ℝ 1 (polynomialResidual P) := by
  apply contDiff_pi.mpr
  intro j
  rcases mem_originalIndex_or_prependedIndex j with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · let ℓ : (Fin (p + n) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (originalIndex p n i)
    simp only [polynomialResidual, prependVector_originalIndex, Function.comp_apply]
    change ContDiff ℝ 1 (⇑ℓ)
    exact ℓ.contDiff
  · simpa only [polynomialResidual, prependVector_prependedIndex] using
      (contDiff_eval_mvPolynomial (P i) (s := 1))

private theorem fderiv_polynomialResidual_original (P : Fin n → MvPolynomial (Fin (p + n)) ℝ)
    (z v : Fin (p + n) → ℝ) (i : Fin p) :
    fderiv ℝ (polynomialResidual P) z v (originalIndex p n i) = v (originalIndex p n i) := by
  have hD := ((contDiff_polynomialResidual P).differentiable (by norm_num) z).hasFDerivAt
  let proj : (Fin (p + n) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (originalIndex p n i)
  have h := proj.hasFDerivAt.comp z hD
  have heq : proj ∘ polynomialResidual P = proj := by
    ext q
    exact prependVector_originalIndex (q ∘ originalIndex p n) n _ i
  rw [heq] at h
  exact congrArg (fun L : (Fin (p + n) → ℝ) →L[ℝ] ℝ => L v) (h.unique proj.hasFDerivAt)

private theorem fderiv_polynomialResidual_prepended (P : Fin n → MvPolynomial (Fin (p + n)) ℝ)
    (z v : Fin (p + n) → ℝ) (i : Fin n) :
    fderiv ℝ (polynomialResidual P) z v (prependedIndex p n i) =
      ∑ j, eval z (pderiv j (P i)) * v j := by
  have hD := ((contDiff_polynomialResidual P).differentiable (by norm_num) z).hasFDerivAt
  let proj : (Fin (p + n) → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (prependedIndex p n i)
  have h := proj.hasFDerivAt.comp z hD
  have heq : proj ∘ polynomialResidual P = fun q => eval q (P i) := by
    ext q
    exact prependVector_prependedIndex (q ∘ originalIndex p n) n _ i
  rw [heq] at h
  exact (congrArg (fun L : (Fin (p + n) → ℝ) →L[ℝ] ℝ => L v) h.fderiv.symm).trans
    (fderiv_eval_mvPolynomial_apply (P i) z v)

/-- The Jacobian with respect to the state coordinates only. -/
noncomputable def stateJacobian {K : Type*} [CommRing K]
    (P : Fin n → MvPolynomial (Fin (p + n)) K) (z : Fin (p + n) → K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => eval z (pderiv (prependedIndex p n j) (P i))

private theorem fderiv_polynomialResidual_surjective
    (P : Fin n → MvPolynomial (Fin (p + n)) ℝ) (z : Fin (p + n) → ℝ)
    (hj : (stateJacobian P z).det ≠ 0) : Function.Surjective (fderiv ℝ (polynomialResidual P)
      z) := by
  classical
  let L := fderiv ℝ (polynomialResidual P) z
  let J := stateJacobian P z
  have hs : Function.Surjective J.mulVec :=
    Matrix.mulVec_surjective_iff_isUnit.mpr (J.isUnit_iff_isUnit_det.mpr
      (isUnit_iff_ne_zero.mpr hj))
  intro y
  let u := prependVector (y ∘ originalIndex p n) n (fun _ => 0)
  obtain ⟨v, hv⟩ := hs (fun i => y (prependedIndex p n i) - L u (prependedIndex p n i))
  let w := prependVector (fun _ : Fin p => 0) n v
  refine ⟨u + w, eq_of_blockCoordinates ?_ ?_⟩
  · intro i
    rw [fderiv_polynomialResidual_original, Pi.add_apply]
    simp [u, w]
  · intro i
    have hw : L w (prependedIndex p n i) = (J *ᵥ v) i := by
      change fderiv ℝ (polynomialResidual P) z w (prependedIndex p n i) = _
      rw [fderiv_polynomialResidual_prepended, sum_blockCoordinates]
      simp [w, Matrix.mulVec, dotProduct, J, stateJacobian]
    change L (u + w) _ = _
    rw [map_add, Pi.add_apply, hw, hv]
    simp

end PolynomialSystems
