import SchubertSandwich.Paper.CompressionSlabCoverage
import SchubertSandwich.Paper.CompressionSlabTable

/-! # Exact rational meaning of each serialized inequality -/

noncomputable section

namespace Sandwich

open CubeCovers CubeCovers.DiscrepancySlab LinearProgramming Matrix
open scoped BigOperators Classical

private theorem rational_descriptor_getElem? {d : ℕ} (hd : 0 < d) (data : RationalAffineData d)
    (h K δ : ℚ) (normal : Fin d → ℚ) (i : ℕ) (row : Fin d) (negative : Bool) (pivot : Fin d)
    (hslot : let hg := data.RationalGood δ K h
      let hsmall := data.inverseNorm ^ 2 * h ≤ 1
      (hg → hsmall → i < 2 * d ∧ row.val = i / 2 ∧ negative = decide (i % 2 = 1)) ∧
      (hg → ¬hsmall → i = 0 ∧
        IsFirstAbsMax (fun j => ∑ k, |rationalMatrixInverse data.linear j k|) row) ∧
      (¬hg → i = 0))
    (hp : IsFirstAbsMax (discrepancySlabAt data h K δ normal row negative pivot).row pivot) :
    (discrepancySlabList hd data h K δ normal)[i]? =
      some (discrepancySlabAt data h K δ normal row negative pivot) := by
  classical
  by_cases hg : data.RationalGood δ K h
  · by_cases hs : data.inverseNorm ^ 2 * h ≤ 1
    · obtain ⟨hi, hj, hn⟩ := hslot.1 hg hs
      simp only [discrepancySlabAt, ite_eq_left hg, ite_eq_left hs] at hp
      simp only [discrepancySlabList, discrepancySlabAt, ite_eq_left hg, ite_eq_left hs,
        signedSlabList, List.getElem?_ofFn, dite_eq_left hi]
      have hrow : signedSlabRow (⟨i, hi⟩ : Fin (2 * d)) = row := Fin.ext hj.symm
      rw [hrow, ← hn, firstAbsMaxIndex_eq hd (signedInverseRow data row negative) pivot hp]
    · obtain ⟨hi, hj⟩ := hslot.2.1 hg hs
      simp only [discrepancySlabAt, ite_eq_left hg, ite_eq_right hs] at hp
      rw [discrepancySlabList, ite_eq_left hg, ite_eq_right hs, hi]
      simp only [List.getElem?_cons_zero, maximalInverseSlab, discrepancySlabAt, ite_eq_left hg,
        ite_eq_right hs, firstAbsMaxIndex_eq hd _ row hj,
        firstAbsMaxIndex_eq hd (rationalMatrixInverse data.linear row) pivot hp]
  · have hi := hslot.2.2 hg
    simp only [discrepancySlabAt, ite_eq_right hg] at hp
    simp only [discrepancySlabList, discrepancySlabAt, ite_eq_right hg, hi,
      List.getElem?_cons_zero, firstAbsMaxIndex_eq hd normal pivot hp]

/-- The integer case determines exactly the length of the prescribed rational list. -/
theorem compressionSlabList_length {d : ℕ} (hd : 0 < d) (data : RationalAffineData d)
    (h K δ : ℚ) (normal : Fin d → ℚ) (tag : ℕ)
    (ht : tag = if data.RationalGood δ K h then if data.inverseNorm ^ 2 * h ≤ 1 then 1 else 2
      else 0) :
    (discrepancySlabList hd data h K δ normal).length = compressionSlabCount d tag := by
  by_cases hg : data.RationalGood δ K h
  · by_cases hs : data.inverseNorm ^ 2 * h ≤ 1
    · simp [discrepancySlabList, compressionSlabCount, ht, hg, hs, signedSlabList]
    · simp [discrepancySlabList, compressionSlabCount, ht, hg, hs]
  · simp [discrepancySlabList, compressionSlabCount, ht, hg]

/-- Each cleared entry agrees at the same index with the prescribed rational inequality. -/
theorem compressionSlabList_at_agrees {d : ℕ} (hd : 0 < d) (data : RationalAffineData d)
    (B : ℕ → ℕ → ℤ) (D R E K G : ℤ) (hD : 0 < D) (hG : 0 ≤ G)
    (hB : ∀ i j : Fin d, data.linear i j = (B i j : ℚ) / (D : ℚ))
    (h δ : ℚ) (hmesh : h = 2 * (R : ℚ) / (D : ℚ))
    (he : (K : ℚ) * h ^ 2 / 4 = (E : ℚ) / (D : ℚ))
    (hbudget : δ + (K : ℚ) * h = (G : ℚ) / (D : ℚ))
    (k : ℕ) (hk : k < compressionSlabCount d (compressionSlabCase B d D R G)) :
    let tag := compressionSlabCase B d D R G
    let row := compressionSlabRowNumber B d D tag k
    let sign := compressionSlabNegative tag k
    let J := compressionSlabData B d hd D R E K tag row sign
    let L := discrepancySlabList hd data h (K : ℚ) δ (slabNormal data.linear)
    ∃ S c, L[k]? = some S ∧ (0 : ℚ) < c ∧
      (∀ i, (J.row i : ℚ) = c * S.row i) ∧
      (J.lower : ℚ) = c * D * S.lower ∧ (J.upper : ℚ) = c * D * S.upper ∧
      J.pivot = S.pivot := by
  let tag := compressionSlabCase B d D R G
  let j := compressionSlabRowNumber B d D tag k
  let neg := compressionSlabNegative tag k
  let normal := slabNormal data.linear
  have ht : tag = if data.RationalGood δ (K : ℚ) h then
      if data.inverseNorm ^ 2 * h ≤ 1 then 1 else 2 else 0 :=
    compressionSlabCase_eq_rational hd data B D R G hD hG hB h (K : ℚ) δ hmesh hbudget
  change k < compressionSlabCount d tag at hk
  have hj : j < d := by
    by_cases hg : data.RationalGood δ (K : ℚ) h
    · by_cases hs : data.inverseNorm ^ 2 * h ≤ 1
      · have hsmall : tag = 1 := by simp only [ht, ite_eq_left hg, ite_eq_left hs]
        have hk' : k < 2 * d := by simpa [compressionSlabCount, hsmall] using hk
        dsimp only [j, compressionSlabRowNumber]
        rw [ite_eq_left hsmall]
        omega
      · have hlarge : tag = 2 := by simp only [ht, ite_eq_left hg, ite_eq_right hs]
        simpa [j, compressionSlabRowNumber, hlarge] using
          (argmaxIdx_lt (safeInverseRowSum B d D) hd)
    · have hfail : tag = 0 := by simp only [ht, ite_eq_right hg]
      simpa [j, compressionSlabRowNumber, hfail] using hd
  let row : Fin d := ⟨j, hj⟩
  let J := compressionSlabData B d hd D R E K tag row neg
  let S := discrepancySlabAt data h (K : ℚ) δ normal row neg J.pivot
  obtain ⟨c, hc, hr, hl, hu, _⟩ :=
    compressionSlabData_agrees_of_scalars hd data B D R E K G hD hG hB h δ hmesh he hbudget row neg
  have hp : IsFirstAbsMax S.row J.pivot :=
    (compressionSlab_firstAbsMax_iff J.row S.row c hc hr J.pivot).mp
      (compressionSlabData_firstAbsMax B d hd D R E K tag row neg)
  have hpivot : J.pivot = S.pivot := by
    simp only [S, discrepancySlabAt]
    split_ifs <;> rfl
  refine ⟨S, c, ?_, hc, hr, hl, hu, hpivot⟩
  apply rational_descriptor_getElem? hd data h (K : ℚ) δ normal k row neg J.pivot _ hp
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro hg hs
    have hsmall : tag = 1 := by simp only [ht, ite_eq_left hg, ite_eq_left hs]
    exact ⟨by simpa [compressionSlabCount, hsmall] using hk,
      by simp [row, j, compressionSlabRowNumber, hsmall],
      by simp [neg, compressionSlabNegative, hsmall]⟩
  · intro hg hs
    have hlarge : tag = 2 := by simp only [ht, ite_eq_left hg, ite_eq_right hs]
    have hk' : k < 1 := by simpa [compressionSlabCount, hlarge] using hk
    have hgood := inverseGoodTest_iff_rationalGood data B D G hD hG hB h (K : ℚ) δ hbudget
    have hregular := hgood.mp hg
    refine ⟨by omega, ?_⟩
    have hrow : row = ⟨argmaxIdx (safeInverseRowSum B d D) d, argmaxIdx_lt _ hd⟩ := by
      apply Fin.ext
      simp [row, j, compressionSlabRowNumber, hlarge]
    rw [hrow]
    exact compressionInverseRowArgmax_rational hd data B D hD.ne' hB hregular.1
  · intro hg
    have hfail : tag = 0 := by simp only [ht, ite_eq_right hg]
    have hk' : k < 1 := by simpa [compressionSlabCount, hfail] using hk
    omega

end Sandwich
