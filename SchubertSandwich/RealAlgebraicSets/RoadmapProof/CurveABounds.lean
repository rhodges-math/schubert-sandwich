import SchubertSandwich.RealAlgebraicSets.RoadmapProof.CurveAPolarRows
import SchubertSandwich.RealAlgebraicSets.Roadmaps.StandardPartOrder
import SchubertSandwich.RealAlgebraicSets.Roadmaps.BasicCentralTrace

/-! # Bounds and polar points of a deformed fiber

The standard parts of deformed zeros lie in the original fiber. At a nonregular point of the
height, the corresponding polar equations hold.
-/

namespace RealAlgebraicSets.RoadmapProof

open Set MvPolynomial PolynomialSystems RealAlgebraicSets

attribute [local instance] isRealClosed_real

variable {k : ℕ}

/-- The sampling deformation of the squared fiber polynomial. -/
noncomputable abbrev fiberDeformation (p : MvPolynomial (Fin (k + 2)) ℝ) (M₀ : ℝ) (d' : ℕ) (s : ℝ) :
    MvPolynomial (Fin (k + 1)) (InfinitesimalField ℝ) :=
  infinitesimalSamplingDeformation (fiberPolynomial p s ^ 2) (diagonalEnclosingHeight k d' 1 1 M₀)

/-- A point on the deformed fiber solves its deformed equation. -/
theorem eval_deformedFiber_eq_zero_iff (p : MvPolynomial (Fin (k + 2)) ℝ) (M₀ : ℝ) (d' : ℕ) (s : ℝ)
    (z : Fin (k + 1) → InfinitesimalField ℝ) :
    eval z (deformedFiber p M₀ d' s) = 0 ↔ eval z (fiberDeformation p M₀ d' s) = 0 := by
  rw [deformedFiber_eq, eval_mul, eval_C, mul_eq_zero, or_iff_right]
  exact inv_ne_zero (boundedInfinitesimalParameter_pos ℝ).ne'

/-- Evaluation of the deformation: `(1 - η) p(s, z)² + η (Σ zᵢ^{d'} + Σ_{i ≥ 1} zᵢ² - M₀)`. -/
theorem eval_fiberDeformation (p : MvPolynomial (Fin (k + 2)) ℝ) (M₀ : ℝ) (d' : ℕ) (s : ℝ)
    (z : Fin (k + 1) → InfinitesimalField ℝ) :
    eval z (fiberDeformation p M₀ d' s) =
      (1 - (boundedInfinitesimalParameter ℝ).val) *
          (eval z (MvPolynomial.map (infinitesimalFieldConstant ℝ) (fiberPolynomial p s))) ^ 2 +
        (boundedInfinitesimalParameter ℝ).val * ((∑ i, z i ^ d') + (∑ i : Fin k, z i.succ ^ 2) -
          infinitesimalFieldConstant ℝ M₀) := by
  have h := eval₂Hom_samplingDeformation (RingHom.id (InfinitesimalField ℝ)) z
    (MvPolynomial.map (infinitesimalFieldConstant ℝ) (fiberPolynomial p s ^ 2))
    (MvPolynomial.map (infinitesimalFieldConstant ℝ) (diagonalEnclosingHeight k d' 1 1 M₀))
    (boundedInfinitesimalParameter ℝ).val
  change eval z _ = _ at h
  rw [fiberDeformation, infinitesimalSamplingDeformation, h]
  simp [diagonalEnclosingHeight]

/-- The positive infinitesimal is below `1`. -/
theorem boundedInfinitesimalParameter_lt_one : (boundedInfinitesimalParameter ℝ).val < 1 := by
  have h := boundedParameter_infinitesimalOver ℝ 1 one_pos
  rw [map_one] at h
  exact (le_abs_self _).trans_lt h

/-- **Lemma A4a.** Every zero of the deformation lies in the box of radius `ι (M₀ + 1)`. -/
theorem abs_le_of_fiberDeformation_eq_zero (p : MvPolynomial (Fin (k + 2)) ℝ) {M₀ : ℝ} (hM : 0 ≤ M₀)
    {d' : ℕ} (heven : Even d') (hd : 1 ≤ d') (s : ℝ) (z : Fin (k + 1) → InfinitesimalField ℝ)
    (hz : eval z (fiberDeformation p M₀ d' s) = 0) (i : Fin (k + 1)) :
    |z i| ≤ infinitesimalFieldConstant ℝ (M₀ + 1) := by
  let ι := infinitesimalFieldConstant ℝ
  let η := (boundedInfinitesimalParameter ℝ).val
  have hη : 0 < η := boundedInfinitesimalParameter_pos ℝ
  have hη1 : 0 < 1 - η := sub_pos.mpr boundedInfinitesimalParameter_lt_one
  rw [eval_fiberDeformation] at hz
  set A := eval z (MvPolynomial.map ι (fiberPolynomial p s))
  set B := (∑ i, z i ^ d') + (∑ i : Fin k, z i.succ ^ 2) - ι M₀
  have hB : B ≤ 0 := by
    by_contra! hB
    have h1 := mul_pos hη hB
    have h2 := mul_nonneg hη1.le (sq_nonneg A)
    linarith
  have hsq : 0 ≤ ∑ i : Fin k, z i.succ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsingle : z i ^ d' ≤ ∑ i, z i ^ d' :=
    Finset.single_le_sum (f := fun i => z i ^ d') (fun j _ => heven.pow_nonneg _) (Finset.mem_univ
      i)
  have hle : z i ^ d' ≤ ι M₀ := by linarith
  have hM' : 0 ≤ ι M₀ := by simpa using (infinitesimalFieldConstant_strictMono ℝ).monotone hM
  have hι1 : ι (M₀ + 1) = ι M₀ + 1 := by rw [map_add, map_one]
  rw [hι1]
  by_contra! hbig
  have h1 : 1 ≤ |z i| := by linarith
  have h2 : |z i| ≤ |z i| ^ d' := by
    simpa using pow_le_pow_right₀ h1 hd
  rw [heven.pow_abs] at h2
  linarith

/-- **Lemma A4b.** Standard parts of zeros of the deformation lie in the real fiber. -/
theorem standardPartImage_subset_fiber (p : MvPolynomial (Fin (k + 2)) ℝ) (M₀ : ℝ) (d' : ℕ) (s : ℝ)
    (S : Set (Fin (k + 1) → InfinitesimalField ℝ))
    (hS : ∀ z ∈ S, eval z (fiberDeformation p M₀ d' s) = 0) :
    standardPartImage (infinitesimalFieldConstant ℝ) S ⊆ {y | eval (Fin.cons s y) p = 0} := by
  rintro x ⟨w, hw, hnear⟩
  let w₀ (i : Fin (k + 1)) : boundedInfinitesimalSubring ℝ := boundedNearConstant (x i) (w i)
    (hnear i)
  have hst : (fun i => infinitesimalStandardPart hasQuadraticFactors_real (w₀ i)) = x :=
    funext fun i => infinitesimalStandardPart_eq_of_near _ (w₀ i) (x i) (hnear i)
  have h := eval_standardPart_of_bounded_root hasQuadraticFactors_real
    (fiberPolynomial p s ^ 2) (diagonalEnclosingHeight k d' 1 1 M₀) w₀ (hS w hw)
  rw [hst, eval_pow, eval_fiberPolynomial] at h
  exact pow_eq_zero_iff (two_ne_zero) |>.1 h

/-- **Lemma A4f.** At a point where the height `X 0` is not regular on the hypersurface `F = 0`, all
derivatives of `F` in the coordinates other than the first vanish. -/
theorem pderiv_succ_zero_of_not_regular {K : Type} [Field K] [LinearOrder K]
    (F : MvPolynomial (Fin (k + 1)) K) (y : Fin (k + 1) → K)
    (h : ¬BasicRegularPoint ![F] (Fin.elim0 : Fin 0 → MvPolynomial (Fin (k + 1)) K) (X 0) y) :
    ∀ j : Fin k, eval y (pderiv j.succ F) = 0 := by
  by_contra! hne
  obtain ⟨j, hj⟩ := hne
  apply h
  intro t a b
  let g : Fin (k + 1) → K := fun i => eval y (pderiv i F)
  let β := (a 0 - g 0 * t) / g j.succ
  refine ⟨Pi.single 0 t + Pi.single j.succ β, ?_, ?_, fun i => i.elim0⟩
  · rw [Finset.sum_eq_single (0 : Fin (k + 1))]
    · simp [(Fin.succ_ne_zero j)]
    · intro i _ hi
      rw [pderiv_X_of_ne (Ne.symm hi), map_zero, zero_mul]
    · simp
  · intro i
    fin_cases i
    have hg : g j.succ ≠ 0 := hj
    have hsum : (∑ l, eval y (pderiv l F) * (Pi.single 0 t + Pi.single j.succ β : Fin (k + 1) → K)
      l) =
        g 0 * t + g j.succ * β := by
      simp [Pi.single_apply, mul_add, Finset.sum_add_distrib, g]
    simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [hsum]
    simp only [β]
    field_simp
    ring

end RealAlgebraicSets.RoadmapProof
