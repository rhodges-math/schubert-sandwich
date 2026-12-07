import SchubertSandwich.Paper.CompressionCoverage
import SchubertSandwich.Paper.CertifiedMeshes

/-! # Selection of a discrepancy slab

A failed lower event in a retained outer cube selects a signed inverse row or the
prescribed bad-cube normal. Both selections use a first maximal pivot.
-/

namespace Sandwich

open CubeCovers CubeCovers.DiscrepancySlab Matrix
open scoped BigOperators

/-- A rational outer point outside the good core has a certified compression descriptor. -/
theorem exists_compressionCoverage {n s : ℕ} (hn : 0 < n)
    (data : RationalAffineData (coordinateDimension n)) (t : Fin (coordinateDimension n) → ℚ)
    (hA : rationalRowSumMax data.linear ≤ (coverBound n : ℚ) + 1)
    (houter : (fun i => (t i : ℝ)) ∈ cubeOuter (s := s) data)
    (hinner : cubeGood (s := s) data →
      (fun i => (t i : ℝ)) ∉ cubeInner (s := s) data) :
    ∃ (row : Fin (coordinateDimension n)) (negative : Bool) (pivot : Fin (coordinateDimension n)),
      CompressionCoverageCertificate n s data t row negative pivot ∧
      (data.RationalGood (targetMesh n s) (coverBound n) (sourceMesh n s) →
        data.inverseNorm ^ 2 * sourceMesh n s ≤ 1 →
        goodCutoff data (sourceMesh n s) ((coverBound n : ℚ) * sourceMesh n s ^ 2 / 4) ≤
          signedInverseRow data row negative ⬝ᵥ (t - data.value)) ∧
      (data.RationalGood (targetMesh n s) (coverBound n) (sourceMesh n s) →
        ¬data.inverseNorm ^ 2 * sourceMesh n s ≤ 1 →
        IsFirstAbsMax (fun j => ∑ k, |rationalMatrixInverse data.linear j k|) row) ∧
      (¬data.RationalGood (targetMesh n s) (coverBound n) (sourceMesh n s) →
        row = ⟨0, coordinateDimension_pos hn⟩ ∧ negative = false) := by
  classical
  have hd := coordinateDimension_pos hn
  have hh := le_of_lt (sourceMesh_pos n s)
  have hK : (0 : ℚ) ≤ coverBound n := by positivity
  have hδ := le_of_lt (targetMesh_pos n s)
  have hh1 : sourceMesh n s ≤ 1 := by
    have h := (meshMargins hn s).2.1
    exact_mod_cast h.trans (by norm_num : (1 : ℝ) / 32 ≤ 1)
  have hδsmall : targetMesh n s ≤ (coverBound n : ℚ) * sourceMesh n s ^ 2 / 32 := by
    exact_mod_cast (meshMargins hn s).2.2.2.1
  by_cases hg : cubeGood (s := s) data
  · have hgr := (cubeGood_iff_rationalGood n s data).mp hg
    have hout : (fun i => (t i : ℝ)) ∈ inverseBox data.realValue (data.realEquiv hg.1)
        ((sourceMesh n s : ℝ) / 2) (((coverBound n : ℚ) * sourceMesh n s ^ 2 / 4 : ℚ) : ℝ) := by
      simpa [cubeOuter_eq, hg, cubeError] using houter
    have hin : (fun i => (t i : ℝ)) ∉ innerSet data.realValue (data.realEquiv hg.1)
        ((sourceMesh n s : ℝ) / 2) (((coverBound n : ℚ) * sourceMesh n s ^ 2 / 4 : ℚ) : ℝ) := by
      simpa [cubeInner_eq, hg.1, cubeError] using hinner hg
    obtain ⟨row, negative, pivot, hp, hnz, ho, hmax, hmem, hw⟩ :=
      exists_good_discrepancy_slab hd data hg.1 (sourceMesh n s) (coverBound n)
        (targetMesh n s) ((coverBound n : ℚ) * sourceMesh n s ^ 2 / 4)
        hh hh1 hK hδ rfl hgr.2 hA hout hin
    have heq : compressionCoverageSlab n s data row negative pivot =
        if data.inverseNorm ^ 2 * sourceMesh n s ≤ 1 then
          goodSmall data (sourceMesh n s) (coverBound n)
            ((coverBound n : ℚ) * sourceMesh n s ^ 2 / 4) row negative pivot
        else goodLarge data (sourceMesh n s) (coverBound n)
          ((coverBound n : ℚ) * sourceMesh n s ^ 2 / 4) row pivot := by
      simp only [compressionCoverageSlab, discrepancySlabAt, ite_eq_left hgr]
    have hcert : CompressionCoverageCertificate n s data t row negative pivot := by
      apply compressionCoverageCertificate_of_real data t row negative pivot
      all_goals rw [heq]
      · exact hp
      · exact hnz
      · exact ho
      · exact hmem
      · exact hw
    refine ⟨row, negative, pivot, hcert, ?_, fun _ => hmax, ?_⟩
    · intro _ hsmall
      have ht := hcert.member
      rw [heq, ite_eq_left hsmall] at ht
      exact ht.2.1
    · exact fun hbad => (hbad hgr).elim
  · have hgr : ¬data.RationalGood (targetMesh n s) (coverBound n) (sourceMesh n s) :=
      fun h => hg ((cubeGood_iff_rationalGood n s data).mpr h)
    have hσ : 0 ≤ targetMesh n s + (coverBound n : ℚ) * sourceMesh n s := by positivity
    have hbad : data.linear.det = 0 ∨ ¬∀ i,
        (∑ j, |data.linear⁻¹ i j|) *
          (targetMesh n s + (coverBound n : ℚ) * sourceMesh n s) ≤ 1 / 4 := by
      by_cases hdet : data.linear.det = 0
      · exact Or.inl hdet
      · refine Or.inr (fun hall => hgr ⟨hdet, ?_⟩)
        simpa only [RationalAffineData.inverseNorm, rationalMatrixInverse_eq_inv] using
          (rationalRowSumMax_mul_le_iff data.linear⁻¹ _ _ hσ (by norm_num)).mpr hall
    have hrow := LinearProgramming.slabNormal_bad_row_bound data.linear hd _ hσ hbad
    have hout : (fun i => (t i : ℝ)) ∈ slabBox data.realValue
        (fun i => (LinearProgramming.slabNormal data.linear i : ℝ))
        ((((coverBound n : ℚ) + 1) * (sourceMesh n s / 2) +
          (coverBound n : ℚ) * sourceMesh n s ^ 2 / 4 : ℚ) : ℝ)
        (badTolerance data.linear (LinearProgramming.slabNormal data.linear)
          (sourceMesh n s) ((coverBound n : ℚ) * sourceMesh n s ^ 2 / 4) : ℝ) := by
      simpa [cubeOuter_eq, hg, cubeError, badTolerance, rowOneNorm, vecMul, dotProduct,
        Matrix.map_apply] using houter
    obtain ⟨pivot, hp, hunit, ho, hmem, hw⟩ := exists_bad_discrepancy_slab hd data
      (LinearProgramming.slabNormal data.linear) (sourceMesh n s) (coverBound n)
      (targetMesh n s) ((coverBound n : ℚ) * sourceMesh n s ^ 2 / 4)
      hh hh1 hK rfl hδsmall (LinearProgramming.abs_slabNormal_le_one data.linear hd)
      (LinearProgramming.exists_abs_slabNormal_eq_one data.linear hd) hrow hout
    let row : Fin (coordinateDimension n) := ⟨0, hd⟩
    have heq : compressionCoverageSlab n s data row false pivot =
        bad data (LinearProgramming.slabNormal data.linear) (sourceMesh n s) (coverBound n)
          ((coverBound n : ℚ) * sourceMesh n s ^ 2 / 4) pivot := by
      simp only [compressionCoverageSlab, discrepancySlabAt, ite_eq_right hgr]
    have hcert : CompressionCoverageCertificate n s data t row false pivot := by
      apply compressionCoverageCertificate_of_real data t row false pivot
      all_goals rw [heq]
      · exact hp
      · change LinearProgramming.slabNormal data.linear pivot ≠ 0
        intro hz
        simp only [hz, abs_zero] at hunit
        norm_num at hunit
      · exact ho
      · exact hmem
      · exact hw
    exact ⟨row, false, pivot, hcert, fun h => (hgr h).elim,
      fun h => (hgr h).elim, fun _ => ⟨rfl, rfl⟩⟩

end Sandwich
