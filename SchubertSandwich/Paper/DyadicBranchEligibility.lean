import SchubertSandwich.Paper.DyadicCubeContraction
import SchubertSandwich.Paper.CubePredicates
import SchubertSandwich.CompactIncidence.RegularFibers
import SchubertSandwich.CompactIncidence.EvaluationCoordinates

/-! # Branch eligibility on a dyadic source cube -/

namespace Sandwich

open Set Metric CompactIncidence Schubert.FinPermutation CubeCovers

private theorem dyadic_eval_pos (p : ℕ) : 0 < dyadicCubeEvalError p := by
  unfold dyadicCubeEvalError
  positivity

/-- Inverse conditioning puts the added outer inverse radius below one sixteenth of the mesh. -/
theorem dyadicCubeGood_mul_error_le {n p : ℕ}
    {data : RationalAffineData (coordinateDimension n)} (hg : dyadicCubeGood p data) :
    ‖data.realInverse‖ * dyadicCubeError n p ≤ (dyadicCubeSide p : ℝ) / 16 := by
  let h : ℝ := dyadicCubeSide p
  let K : ℝ := coverBound n
  let a := ‖data.realInverse‖
  have hh : 0 ≤ h := by
    dsimp only [h]
    exact_mod_cast (dyadicCubeSide_pos p).le
  have hδ : (0 : ℝ) ≤ dyadicCubeEvalError p := by exact_mod_cast (dyadic_eval_pos p).le
  have hcondition : a * ((dyadicCubeEvalError p : ℝ) + K * h) ≤ 1 / 4 := hg.2
  have hak : a * (K * h) ≤ 1 / 4 := by
    nlinarith only [hcondition, mul_nonneg (norm_nonneg data.realInverse) hδ]
  change a * (K * h ^ 2 / 4) ≤ h / 16
  nlinarith only [mul_le_mul_of_nonneg_right hak hh]

/-- Every point in either outer enclosure is within `(K+1)h` of its affine center. -/
theorem dyadicCubeOuter_norm_sub_le {n p : ℕ} (hn : 0 < n) (hm : DyadicMeshAdmissible n p)
    {data : RationalAffineData (coordinateDimension n)}
    (hA : ‖data.realLinear‖ ≤ (coverBound n : ℝ) + 1)
    {t : Fin (coordinateDimension n) → ℝ} (ht : t ∈ dyadicCubeOuter p data) :
    ‖t - data.realValue‖ ≤ ((coverBound n : ℝ) + 1) * (dyadicCubeSide p : ℝ) := by
  let h : ℝ := dyadicCubeSide p
  let K : ℝ := coverBound n
  have hh : 0 ≤ h := by
    dsimp only [h]
    exact_mod_cast (dyadicCubeSide_pos p).le
  have hK : 0 ≤ K := Nat.cast_nonneg _
  by_cases hg : dyadicCubeGood p data
  · rw [dyadicCubeOuter, dite_eq_left hg] at ht
    have hnorm := norm_sub_le_of_mem_inverseBox ht
    rw [data.realEquiv_toContinuousLinearMap, data.realEquiv_symm_toContinuousLinearMap] at hnorm
    have hr : h / 2 + ‖data.realInverse‖ * dyadicCubeError n p ≤ h := by
      have he := dyadicCubeGood_mul_error_le hg
      change ‖data.realInverse‖ * dyadicCubeError n p ≤ h / 16 at he
      linarith only [he, hh]
    exact hnorm.trans ((mul_le_mul_of_nonneg_right hA (by
      change 0 ≤ h / 2 + ‖data.realInverse‖ * dyadicCubeError n p
      unfold dyadicCubeError
      positivity)).trans (mul_le_mul_of_nonneg_left hr (by positivity)))
  · rw [dyadicCubeOuter, dite_eq_right hg] at ht
    have hb := ht.1
    have h32 : h ≤ 1 / 32 := (dyadicMeshMargins hn hm).2.1
    have hquad : K * h ^ 2 ≤ K * h := by
      have h1 : h ≤ 1 := h32.trans (by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_left h1 (mul_nonneg hK hh)]
    refine hb.trans ?_
    change (K + 1) * (h / 2) + K * h ^ 2 / 4 ≤ (K + 1) * h
    nlinarith only [hquad, hh, mul_nonneg hK hh]

/-- The center test retains every cube containing a point with squared distance below one half. -/
theorem retained_of_small_marker_dyadic {n : ℕ} (hn : 2 ≤ n) (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v) (p : ℕ) (q : Fin (coordinateDimension n) → ℝ)
    (hm : DyadicMeshAdmissible n p)
    (data : RationalAffineData (coordinateDimension n))
    (hdata : data.Approximates (schubertCoords u v w hb) (schubertBranchMarker u v w hb)
      q (dyadicCubeEvalError p))
    {x : Fin (coordinateDimension n) → ℝ}
    (hx : x ∈ closedBall q
      ((dyadicCubeSide p : ℝ) / 2))
    (hactive : schubertBranchMarker u v w hb x < 1 / 2) : cubeRetained data := by
  have herr := (abs_le.mp (schubert_marker_error_on_dyadicCube u v w hb p q data hdata hx)).1
  obtain ⟨_, _, _, _, _, hmargin, _, _⟩ := dyadicMeshMargins (by omega : 0 < n) hm
  rw [cubeRetained_iff_real]
  linarith only [herr, hmargin, hactive]

/-- On a retained cube over the target box every point has squared distance below one half. -/
theorem retained_dyadic_outer_active {n p : ℕ} (hn : 2 ≤ n) (hm : DyadicMeshAdmissible n p)
    (u v w : Equiv.Perm (Fin n)) (hb : length w = length u + length v)
    (q : Fin (coordinateDimension n) → ℝ) (data : RationalAffineData (coordinateDimension n))
    (hdata : data.Approximates (schubertCoords u v w hb) (schubertBranchMarker u v w hb)
      q (dyadicCubeEvalError p))
    (hret : cubeRetained data) {t : Fin (coordinateDimension n) → ℝ}
    (ht : t ∈ targetBox n) (houter : t ∈ dyadicCubeOuter p data) :
    ∀ x ∈ closedBall q ((dyadicCubeSide p : ℝ) / 2),
      schubertBranchMarker u v w hb x < (1 / 2 : ℝ) := by
  let h : ℝ := dyadicCubeSide p
  let δ : ℝ := dyadicCubeEvalError p
  let K : ℝ := coverBound n
  let F := schubertCoords u v w hb
  let energy := schubertBranchMarker u v w hb
  have hn' : 0 < n := by omega
  have hA := norm_dyadic_jacobian_le u v w hb q data hdata
  have hbox := dyadicCubeOuter_norm_sub_le hn' hm hA houter
  obtain ⟨_, _, _, _, _, hmarkerMargin, hnormMargin, hnearMargin⟩ := dyadicMeshMargins hn' hm
  change K * h / 2 + δ < 1 / 2 at hmarkerMargin
  have hsup : ‖F q - t‖ ≤ δ + (K + 1) * h := by
    calc
      ‖F q - t‖ = ‖(F q - data.realValue) + (data.realValue - t)‖ := by
        congr 1
        abel
      _ ≤ ‖F q - data.realValue‖ + ‖data.realValue - t‖ := norm_add_le _ _
      _ ≤ _ := add_le_add hdata.1 (by simpa only [norm_sub_rev] using hbox)
  have hEuclidean : ‖WithLp.toLp 2 (F q) - WithLp.toLp 2 t‖ < (1 / 100 : ℝ) := by
    change ‖WithLp.toLp 2 (F q - t)‖ < _
    exact ((norm_toLp_two_le _).trans
      ((mul_le_mul_of_nonneg_left hsup (Real.sqrt_nonneg _)).trans hnormMargin)).trans_lt
        hnearMargin
  have hnear : infDist (WithLp.toLp 2 (F q)) (WithLp.toLp 2 '' targetBox n) ≤
      (1 / 100 : ℝ) :=
    (infDist_le_dist_of_mem (mem_image_of_mem _ ht)).trans
      (by simpa only [dist_eq_norm] using hEuclidean.le)
  have hmarker : energy q ≤ 1 + δ := by
    have hret' := (cubeRetained_iff_real data).mp hret
    have herr := (abs_le.mp hdata.2.2).2
    linarith only [hret', herr]
  have hh : 0 ≤ h := by
    dsimp only [h]
    exact_mod_cast (dyadicCubeSide_pos p).le
  have hKh : 0 ≤ K * h := mul_nonneg (Nat.cast_nonneg _) hh
  have hmargin : 1 + δ < (3 / 2 : ℝ) := by linarith only [hmarkerMargin, hKh]
  have hsmall : energy q < (1 / 200 : ℝ) := by
    obtain ⟨h₁, h₂⟩ := schubertIncidence_mem_unitaryGroup u v w hb q
    rcases targetBox_branch_alternative hn' h₁ h₂ hnear with hsmall | hlarge
    · exact hsmall
    · change (39 / 10 : ℝ) < energy q at hlarge
      linarith only [hlarge, hmarker, hmargin]
  intro x hx
  have hvar := (analytic_bounds_global n u v w hb x q).2.2
  have hvar' : |energy x - energy q| ≤ K * (h / 2) := by
    apply (show |energy x - energy q| ≤ K * ‖x - q‖ by
      simpa only [energy, K, coverBound_cast, coordinateDimension] using hvar).trans
    exact mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.mp hx) (Nat.cast_nonneg _)
  have hmesh : (K + 1) * h < 1 / 200 := by
    change 2 * (coordinateDimension n : ℝ) * (K + 1) * h < 1 / 100 at hnearMargin
    have hd : (1 : ℝ) ≤ coordinateDimension n := by
      exact_mod_cast Nat.succ_le_iff.mpr (coordinateDimension_pos hn')
    nlinarith only [hnearMargin,
      mul_le_mul_of_nonneg_right hd (show 0 ≤ (K + 1) * h by
        exact mul_nonneg (add_nonneg (Nat.cast_nonneg _) zero_le_one) hh)]
  have hhalf : K * (h / 2) < 1 / 4 := by linarith only [hmesh, hh]
  linarith only [(abs_le.mp hvar').2, hsmall, hhalf]

end Sandwich
