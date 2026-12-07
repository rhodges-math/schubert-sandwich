import SchubertSandwich.CompactIncidence.BranchSeparation
import SchubertSandwich.CompactIncidence.OperatorBranch
import Mathlib.Analysis.Analytic.Constructions

/-! # The positive section of the target coordinates

Decoding the two real coordinate blocks and applying the binomial positive branch
gives a real-analytic section on the target box, with the required active marker.
-/

namespace CompactIncidence

open scoped Classical Matrix.Norms.Frobenius ComplexOrder

variable {n : ℕ}

/-- The real-linear map decoding one target coordinate block. -/
noncomputable def targetHermitianCLM (a : Fin 2) :
    (Fin (2 * (n * n)) → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => targetHermitian y a
      map_add' := by
        intro y z
        ext i j
        by_cases hij : i = j <;> by_cases hji : j < i <;>
          simp [targetHermitian, hermitianMatrix, hij, hji] <;> ring
      map_smul' := by
        intro c y
        ext i j
        by_cases hij : i = j <;> by_cases hji : j < i <;>
          simp [targetHermitian, hermitianMatrix, hij, hji, Complex.real_smul] <;> ring }

/-- The decoded Hermitian block depends real-analytically on all target coordinates. -/
theorem targetHermitian_analyticAt (y : Fin (2 * (n * n)) → ℝ) (a : Fin 2) :
    AnalyticAt ℝ (fun z => targetHermitian z a) y :=
  (targetHermitianCLM a).analyticAt y

/-- Apply the positive binomial branch to both decoded Hermitian target blocks. -/
noncomputable def positiveTargetChart (y : Fin (2 * (n * n)) → ℝ) :
    Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ :=
  (positiveBranch (targetHermitian y 0), positiveBranch (targetHermitian y 1))

/-- The positive chart is an exact section of the target coordinate projection. -/
theorem targetCoords_positiveTargetChart (y : Fin (2 * (n * n)) → ℝ) :
    targetCoords (positiveTargetChart y) = y := by
  funext a
  obtain ⟨⟨b, i, j⟩, rfl⟩ := (targetIndexEquiv n).surjective a
  fin_cases b
  · change targetCoords (positiveTargetChart y) (targetIndexEquiv n (0, (i, j))) = _
    rw [targetCoords_first]
    change hermitianCoords (imaginaryHermitian (positiveBranch (targetHermitian y 0))) i j = _
    rw [imaginaryHermitian_positiveBranch (targetHermitian_isHermitian y 0)]
    exact congrArg (fun H => H i j) (hermitianCoords_hermitianMatrix _)
  · change targetCoords (positiveTargetChart y) (targetIndexEquiv n (1, (i, j))) = _
    rw [targetCoords_second]
    change hermitianCoords (imaginaryHermitian (positiveBranch (targetHermitian y 1))) i j = _
    rw [imaginaryHermitian_positiveBranch (targetHermitian_isHermitian y 1)]
    exact congrArg (fun H => H i j) (hermitianCoords_hermitianMatrix _)

/-- Target-box points decode to a Hermitian pair of total squared norm below one four-hundredth. -/
theorem targetBox_decoded_small (hn : 0 < n) {y : Fin (2 * (n * n)) → ℝ}
    (hy : y ∈ targetBox n) :
    ‖targetHermitian y 0‖ ^ 2 + ‖targetHermitian y 1‖ ^ 2 < (1 / 20 : ℝ) ^ 2 := by
  have hnorm := targetBox_norm_lt hn hy
  have hsquare := (sq_lt_sq₀ (norm_nonneg (WithLp.toLp 2 y))
    (by norm_num : (0 : ℝ) ≤ 1 / 50)).mpr hnorm
  nlinarith [targetHermitian_norm_sq_le y]

/-- Both decoded target matrices lie in the unit ball on the target box. -/
theorem targetBox_decoded_norm_lt (hn : 0 < n) {y : Fin (2 * (n * n)) → ℝ}
    (hy : y ∈ targetBox n) : ‖targetHermitian y 0‖ < 1 ∧ ‖targetHermitian y 1‖ < 1 := by
  have hsmall := targetBox_decoded_small hn hy
  have hsq₁ : ‖targetHermitian y 0‖ ^ 2 < (1 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ‖targetHermitian y 1‖]
  have hsq₂ : ‖targetHermitian y 1‖ ^ 2 < (1 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg ‖targetHermitian y 0‖]
  exact ⟨(sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp hsq₁,
    (sq_lt_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp hsq₂⟩

/-- The positive target chart is real-analytic where both decoded matrices have norm below one. -/
theorem positiveTargetChart_analyticAt {y : Fin (2 * (n * n)) → ℝ}
    (hfirst : ‖targetHermitian y 0‖ < 1) (hsecond : ‖targetHermitian y 1‖ < 1) :
    AnalyticAt ℝ positiveTargetChart y := by
  have hfirstAnalytic := (positiveBranch_analyticAt hfirst).restrictScalars (𝕜 := ℝ)
  have hsecondAnalytic := (positiveBranch_analyticAt hsecond).restrictScalars (𝕜 := ℝ)
  exact (hfirstAnalytic.comp (f := fun z => targetHermitian z 0)
    (targetHermitian_analyticAt y 0)).prod
      (hsecondAnalytic.comp (f := fun z => targetHermitian z 1)
        (targetHermitian_analyticAt y 1))

/-- Every target-box point is in the real-analytic domain of the positive chart. -/
theorem positiveTargetChart_analyticOn (hn : 0 < n) :
    AnalyticOnNhd ℝ positiveTargetChart (targetBox n) := by
  intro y hy
  obtain ⟨hfirst, hsecond⟩ := targetBox_decoded_norm_lt hn hy
  exact positiveTargetChart_analyticAt hfirst hsecond

/-- On the target box the positive chart has marker less than one two-hundredth. -/
theorem positiveTargetChart_marker_small (hn : 0 < n) {y : Fin (2 * (n * n)) → ℝ}
    (hy : y ∈ targetBox n) :
    squaredIdentityDistance (positiveTargetChart y).1 +
      squaredIdentityDistance (positiveTargetChart y).2 < (1 / 200 : ℝ) :=
  positiveBranch_pair_small (targetHermitian_isHermitian y 0) (targetHermitian_isHermitian y 1)
    (targetBox_decoded_small hn hy)

/-- The positive target chart takes target-box points to a unitary pair. -/
theorem positiveTargetChart_unitary (hn : 0 < n) {y : Fin (2 * (n * n)) → ℝ}
    (hy : y ∈ targetBox n) :
    (positiveTargetChart y).1 ∈ Matrix.unitaryGroup (Fin n) ℂ ∧
      (positiveTargetChart y).2 ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  obtain ⟨hfirst, hsecond⟩ := targetBox_decoded_norm_lt hn hy
  exact ⟨positiveBranch_mem_unitary (targetHermitian_isHermitian y 0) hfirst,
    positiveBranch_mem_unitary (targetHermitian_isHermitian y 1) hsecond⟩

/-- The chart is the unique unitary target with the specified coordinates in the active gate. -/
theorem positiveTargetChart_gated_iff (hn : 0 < n) {y : Fin (2 * (n * n)) → ℝ}
    (hy : y ∈ targetBox n) {G₁ G₂ : Matrix (Fin n) (Fin n) ℂ}
    (hG₁ : G₁ ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hG₂ : G₂ ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    (targetCoords (G₁, G₂) = y ∧
      squaredIdentityDistance G₁ + squaredIdentityDistance G₂ < (1 / 2 : ℝ)) ↔
      (G₁, G₂) = positiveTargetChart y := by
  constructor
  · rintro ⟨hcoords, hmarker⟩
    have hnear : Metric.infDist (WithLp.toLp 2 (targetCoords (G₁, G₂)))
        (WithLp.toLp 2 '' targetBox n) ≤ 1 / 100 := by
      rw [hcoords, Metric.infDist_zero_of_mem (Set.mem_image_of_mem _ hy)]
      norm_num
    have hsmall := targetBox_near_imaginary_small hn hnear
    have hpositive : (realHermitian G₁).PosDef ∧ (realHermitian G₂).PosDef := by
      by_contra hnot
      have hlarge := unitary_pair_wrong_distance hG₁ hG₂ hsmall hnot
      linarith
    have hdecode₁ : targetHermitian y 0 = imaginaryHermitian G₁ := by
      rw [← hcoords, targetHermitian_first]
    have hdecode₂ : targetHermitian y 1 = imaginaryHermitian G₂ := by
      rw [← hcoords, targetHermitian_second]
    apply Prod.ext
    · change G₁ = positiveBranch (targetHermitian y 0)
      rw [hdecode₁]
      exact ((hermitianInverse_spec n).2 G₁ hG₁ hpositive.1).2.symm
    · change G₂ = positiveBranch (targetHermitian y 1)
      rw [hdecode₂]
      exact ((hermitianInverse_spec n).2 G₂ hG₂ hpositive.2).2.symm
  · intro hchart
    have hcoords : targetCoords (G₁, G₂) = y := by
      rw [hchart, targetCoords_positiveTargetChart]
    have hsmall := positiveTargetChart_marker_small hn hy
    have hfirst := congrArg Prod.fst hchart
    have hsecond := congrArg Prod.snd hchart
    rw [← hfirst, ← hsecond] at hsmall
    exact ⟨hcoords, lt_trans hsmall (by norm_num)⟩

end CompactIncidence
