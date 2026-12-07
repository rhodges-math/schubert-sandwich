import SchubertSandwich.Paper.AffineApproximation
import SchubertSandwich.Paper.DyadicMeshMargins
import SchubertSandwich.Paper.DyadicCubeSets
import SchubertSandwich.CubeCovers.DiscrepancyList
import SchubertSandwich.CubeCovers.RationalTests
import SchubertSandwich.LinearProgramming.Matrix.RowReductionBounds

/-! # The three-case discrepancy list for a dyadic source cube -/

namespace Sandwich

open CubeCovers CubeCovers.DiscrepancySlab Matrix Set CompactIncidence Encodings

/-- The failed inverse test certifies the required bound for the canonical normal. -/
theorem dyadic_normal_bounds {n p : ℕ} (hn : 0 < n)
    (data : RationalAffineData (coordinateDimension n))
    (hbad : ¬data.RationalGood (dyadicCubeEvalError p) (coverBound n) (dyadicCubeSide p)) :
    let normal := LinearProgramming.slabNormal data.linear
    let σ := dyadicCubeEvalError p + (coverBound n : ℚ) * dyadicCubeSide p
    (∀ i, |normal i| ≤ 1) ∧ (∃ i, |normal i| = 1) ∧
      (∑ i, |(normal ᵥ* data.linear) i|) ≤ 4 * (coordinateDimension n : ℚ) * σ := by
  dsimp only
  let σ := dyadicCubeEvalError p + (coverBound n : ℚ) * dyadicCubeSide p
  have hd := coordinateDimension_pos hn
  have hσ : 0 ≤ σ := by unfold σ dyadicCubeEvalError dyadicCubeSide; positivity
  have hbad' : data.linear.det = 0 ∨ ¬∀ i,
      (∑ j, |data.linear⁻¹ i j|) * σ ≤ 1 / 4 := by
    by_cases hdet : data.linear.det = 0
    · exact Or.inl hdet
    · refine Or.inr (fun hall => hbad ⟨hdet, ?_⟩)
      simpa only [RationalAffineData.inverseNorm, rationalMatrixInverse_eq_inv] using
        (rationalRowSumMax_mul_le_iff data.linear⁻¹ _ _ hσ (by norm_num)).mpr hall
  exact ⟨LinearProgramming.abs_slabNormal_le_one data.linear hd,
    LinearProgramming.exists_abs_slabNormal_eq_one data.linear hd,
    LinearProgramming.slabNormal_bad_row_bound data.linear hd σ hσ hbad'⟩

/-- The discrepancy list used on a source cube is independent of the target. -/
noncomputable def dyadicDiscrepancySlabs {n : ℕ} (p : ℕ) (hn : 0 < n)
    (data : RationalAffineData (coordinateDimension n)) :
    List (DiscrepancySlab ℚ (coordinateDimension n)) :=
  discrepancySlabList (coordinateDimension_pos hn) data (dyadicCubeSide p) (coverBound n)
    (dyadicCubeEvalError p) (LinearProgramming.slabNormal data.linear)

private theorem dyadic_discrepancy_margins {n p : ℕ} (hn : 0 < n)
    (hsmall : (dyadicCubeSide p : ℝ) ≤ 1 / (1000 * coordinateDimension n *
      ((coverBound n : ℝ) + 1))) :
    dyadicCubeSide p ≤ 1 ∧
      dyadicCubeEvalError p ≤ (coverBound n : ℚ) * dyadicCubeSide p ^ 2 / 32 := by
  have hm := dyadicMeshMargins hn hsmall
  dsimp only at hm
  have h32 : (dyadicCubeSide p : ℝ) ≤ 1 := hm.2.1.trans (by norm_num)
  exact ⟨by exact_mod_cast h32, by exact_mod_cast hm.2.2.2.1⟩

/-- The canonical list has at most `2d` inequalities, covers discrepancies,
and uniformly restricts the first largest absolute coordinate in each row. -/
theorem dyadicDiscrepancySlabs_spec {n p : ℕ} (hn : 0 < n)
    (data : RationalAffineData (coordinateDimension n))
    (hsmall : (dyadicCubeSide p : ℝ) ≤
      1 / (1000 * coordinateDimension n * ((coverBound n : ℝ) + 1)))
    (hA : rationalRowSumMax data.linear ≤ (coverBound n : ℚ) + 1) :
    let d := coordinateDimension n
    let h := dyadicCubeSide p
    let K := coverBound n
    let L := dyadicDiscrepancySlabs p hn data
    L.length ≤ 2 * d ∧
    (∀ t ∈ dyadicCubeOuter p data, (dyadicCubeGood p data → t ∉ dyadicCubeInner p data) →
      ‖t - data.realValue‖ ≤ ((K : ℝ) + 1) * (h : ℝ) ∧
      ∃ S ∈ L, t ∈ S.realCast.region data.realValue) ∧
    ∀ S ∈ L, IsFirstAbsMax S.row S.pivot ∧ S.row S.pivot ≠ 0 ∧ S.lower ≤ S.upper ∧
      ∀ x : Fin d → ℝ,
        S.realCast.pivotUpper data.realValue x - S.realCast.pivotLower data.realValue x ≤
        8 * d * ((K : ℝ) + 1) ^ 2 * ((h : ℝ) * Real.sqrt (h : ℝ)) := by
  let d := coordinateDimension n
  let h := dyadicCubeSide p
  let K : ℚ := coverBound n
  let δ := dyadicCubeEvalError p
  let normal := LinearProgramming.slabNormal data.linear
  let ε := K * h ^ 2 / 4
  have hd := coordinateDimension_pos hn
  have hh : 0 ≤ h := by unfold h dyadicCubeSide; positivity
  have hK : 0 ≤ K := by positivity
  have hδ : 0 ≤ δ := by unfold δ dyadicCubeEvalError; positivity
  obtain ⟨hh1, hδsmall⟩ := dyadic_discrepancy_margins hn hsmall
  have hnorm := dyadic_normal_bounds (p := p) hn data
  have hcast := data.good_cast_iff δ K h
  refine ⟨length_discrepancySlabList_le hd data h K δ normal, ?_, ?_⟩
  · intro t hout hin
    have hpassing (hg : data.RationalGood δ K h) :
        t ∈ inverseBox data.realValue (data.realEquiv hg.1) ((h : ℝ) / 2) (ε : ℝ) ∧
          t ∉ innerSet data.realValue (data.realEquiv hg.1) ((h : ℝ) / 2) (ε : ℝ) := by
      have hgood : dyadicCubeGood p data := hcast.mpr hg
      have h1 := hout
      have h2 := hin hgood
      simp only [dyadicCubeOuter, dite_eq_left hgood, dyadicCubeInner, dite_eq_left hg.1] at h1 h2
      simpa only [dyadicCubeError, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
        Rat.cast_ofNat, h, K, ε] using And.intro h1 h2
    have hfailing (hbad : ¬data.RationalGood δ K h) :
        t ∈ slabBox data.realValue (fun i => (normal i : ℝ))
          (((K + 1) * (h / 2) + ε : ℚ) : ℝ) (badTolerance data.linear normal h ε : ℝ) := by
      have hb : ¬dyadicCubeGood p data := fun hg => hbad (hcast.mp hg)
      simp only [dyadicCubeOuter, dite_eq_right hb] at hout
      have hcastRat (r : ℚ) : algebraMap ℚ ℝ r = (r : ℝ) := rfl
      simpa only [dyadicCubeError, h, K, normal, badTolerance, rowOneNorm, Rat.cast_mul,
        Rat.cast_add, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one,
        Rat.cast_sum, Rat.cast_abs, vecMul, dotProduct, Matrix.map_apply, ε, hcastRat] using hout
    obtain ⟨S, hS, hmem⟩ := discrepancySlabList_covers hd data h K δ normal
      hh hh1 hK hδ hδsmall hA hnorm t hpassing hfailing
    refine ⟨?_, S, hS, hmem⟩
    have hradius : S.radius = (K + 1) * h := by
      rw [discrepancySlabList] at hS
      split_ifs at hS
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hS
        rfl
      · rw [List.mem_singleton] at hS
        rw [hS]
        rfl
      · rw [List.mem_singleton] at hS
        rw [hS]
        rfl
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i
    have hi := hmem.1 i
    simpa only [DiscrepancySlab.realCast, Pi.sub_apply, Real.norm_eq_abs, hradius,
      Rat.cast_mul, Rat.cast_add, Rat.cast_natCast, Rat.cast_one, K] using hi
  · intro S hS
    have hs := discrepancySlabList_width hd data h K δ normal hh hh1 hK hδsmall hA hnorm S hS
    refine ⟨hs.1, hs.2.1, hs.2.2.1, ?_⟩
    intro x
    simpa only [discrepancyWidthBound, Rat.cast_natCast, K, mul_assoc] using hs.2.2.2 x

end Sandwich
