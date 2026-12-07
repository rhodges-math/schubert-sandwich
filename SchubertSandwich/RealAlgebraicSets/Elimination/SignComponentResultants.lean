import SchubertSandwich.PolynomialSystems.Elimination.FiniteLiftedSigns
import SchubertSandwich.RealAlgebraicSets.Elimination.FeasibleResultantSamples
import SchubertSandwich.PolynomialSystems.Elimination.ProjectedResultantSamples

/-! # Projected resultant factors sample every connected sign component -/

namespace PolynomialSystems

open MvPolynomial Set
open scoped Classical

variable {ι : Type*} [Fintype ι] {n : ℕ}

/-- The finite coefficient family in the lifted variables meets every connected
sign component via an affine factor of one projected resultant. -/
theorem exists_resultant_sample_in_signComponent (g : ι → MvPolynomial (Fin n) ℝ)
    (s : ι → SignType) {d : ℕ} (hd : 1 < d) (he : Even d)
    (hg : ∀ i, (g i).totalDegree ≤ d - 1)
    (a : Option (LiftedSignTest ι) → ℝ) (ha : ∀ i, 0 < a i) (ha₀ : 1 ≤ a none)
    (haInj : Function.Injective a)
    (x : Fin n → ℝ) (hx : ∀ i, SignType.sign (aeval x (g i)) = s i) :
    let G := finiteLiftedSignTest g
    let S := liftedSignConstraints s
    let f : MvPolynomial (Fin (n + 1)) ℝ := diagonalMomentConstraint d (a none)
    let D₀ := 2 * d * (1 + (n + 1))
    let q := (negativePurePowers D₀ : MvPolynomial (Fin (n + 1)) ℝ)
    ∃ (D : ActiveConstraintSet S (n + 1)) (k j ell : ℕ)
      (I : Finset (Fin ((D₀ - 1) ^ (n + 1)))) (c : ℂ)
      (v : Fin ((D₀ - 1) ^ (n + 1)) → Option (Fin n) → ℂ)
      (y : Fin n → ℝ),
      c ≠ 0 ∧ (∀ i ∈ I, v i ≠ 0) ∧
      map Complex.ofRealHom (projectedGradientCoefficient
        (deformedStationarityLine f G (a ∘ some) d D.val) q (D₀ - 1) k j ell) =
        C c * ∏ i ∈ I, projectiveLinear (v i) ∧
      y ∈ connectedComponentIn {x : Fin n → ℝ | ∀ i, SignType.sign (aeval x (g i)) = s i} x ∧
      ∃ i ∈ I, v i none ≠ 0 ∧ ∀ j, (y j : ℂ) = v i (some j) / v i none := by
  let G := finiteLiftedSignTest g
  let S := liftedSignConstraints s
  let f : MvPolynomial (Fin (n + 1)) ℝ := diagonalMomentConstraint d (a none)
  let D₀ := 2 * d * (1 + (n + 1))
  let q : MvPolynomial (Fin (n + 1)) ℝ := negativePurePowers D₀
  have hDeg (i : LiftedSignTest ι) : (G i).totalDegree ≤ d := by
    have h := finiteLiftedSignTest_degree_le g hg i
    rwa [Nat.sub_add_cancel (by omega)] at h
  have hLift : x ∈ (fun z : Fin (n + 1) → ℝ => z ∘ Fin.succ) '' polynomialFeasibleSet G S := by
    rw [image_finiteLiftedSignFeasible_eq g s]
    exact hx
  obtain ⟨z, hz, hProj⟩ := hLift
  obtain ⟨samples, hSamples⟩ :=
    exists_feasible_resultant_samples (by omega : 0 < n + 1) hd he G S (fun i _ => hDeg i) a ha
      ha₀ haInj
  obtain ⟨w, D, i, hw, hi₀, hi⟩ := hSamples z hz
  let P := deformedStationarityLine f G (a ∘ some) d D.val
  obtain ⟨ell, I, c, hc, hv, hFactor, hRows⟩ :=
    exists_projectedGradient_factors P q (samples D)
  let v := fun r => projectLiftedRow ((samples D).rows r)
  let y := w ∘ Fin.succ
  have hy := image_finiteLiftedSignComponent_subset g s z hz (mem_image_of_mem _ hw)
  change z ∘ Fin.succ = x at hProj
  rw [hProj] at hy
  obtain ⟨hiI, hDenom, hCoord⟩ := hRows i hi₀
  refine ⟨D, (samples D).orderFirst, (samples D).orderSecond, ell, I, c, v, y,
    hc, hv, hFactor, hy, i, hiI, ?_, fun j => ?_⟩
  · rw [show v i none = (samples D).rows i none from hDenom]
    exact hi₀
  · change (w j.succ : ℂ) = projectLiftedRow ((samples D).rows i) (some j) /
      projectLiftedRow ((samples D).rows i) none
    rw [hCoord j, hDenom]
    exact hi j.succ

end PolynomialSystems
