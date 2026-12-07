import SchubertSandwich.CubeCovers.DiscrepancyCover

/-! # Ordered lists of discrepancy inequalities -/

open Matrix Set

namespace CubeCovers

open DiscrepancySlab

/-- The least absolute-value maximizer of a row. -/
noncomputable def firstAbsMaxIndex {d : ℕ} (hd : 0 < d) (row : Fin d → ℚ) : Fin d :=
  Classical.choose (exists_unique_firstAbsMax hd row).exists

/-- The chosen pivot is the first absolute-value maximizer. -/
theorem firstAbsMaxIndex_spec {d : ℕ} (hd : 0 < d) (row : Fin d → ℚ) :
    IsFirstAbsMax row (firstAbsMaxIndex hd row) :=
  Classical.choose_spec (exists_unique_firstAbsMax hd row).exists

/-- Every first maximum agrees with the chosen index. -/
theorem firstAbsMaxIndex_eq {d : ℕ} (hd : 0 < d) (row : Fin d → ℚ) (j : Fin d)
    (hj : IsFirstAbsMax row j) : firstAbsMaxIndex hd row = j := by
  have hp := firstAbsMaxIndex_spec hd row
  exact le_antisymm (hp.2 _ hj.1) (hj.2 _ hp.1)

/-- The slot `2*j+b` selects row `j` and its sign `b`. -/
def signedSlabRow {d : ℕ} (k : Fin (2 * d)) : Fin d :=
  ⟨k.val / 2, (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa only [Nat.mul_comm] using k.isLt)⟩

/-- The rows for a well-conditioned inverse, each followed by its negative. -/
noncomputable def signedSlabList {d : ℕ} (hd : 0 < d) (data : RationalAffineData d)
    (h K ε : ℚ) : List (DiscrepancySlab ℚ d) :=
  List.ofFn fun k : Fin (2 * d) =>
    let j := signedSlabRow k
    let negative := decide (k.val % 2 = 1)
    goodSmall data h K ε j negative (firstAbsMaxIndex hd (signedInverseRow data j negative))

/-- The first maximum one-norm inverse row gives the sole large-inverse inequality. -/
noncomputable def maximalInverseSlab {d : ℕ} (hd : 0 < d) (data : RationalAffineData d)
    (h K ε : ℚ) : DiscrepancySlab ℚ d :=
  let j := firstAbsMaxIndex hd fun j => ∑ i, |rationalMatrixInverse data.linear j i|
  goodLarge data h K ε j (firstAbsMaxIndex hd (rationalMatrixInverse data.linear j))

/-- One rational descriptor selected by the case, row, sign and pivot. -/
noncomputable abbrev discrepancySlabAt {d : ℕ} (data : RationalAffineData d)
    (h K δ : ℚ) (normal : Fin d → ℚ) (row : Fin d) (negative : Bool) (pivot : Fin d) :
    DiscrepancySlab ℚ d := by
  classical
  let ε := K * h ^ 2 / 4
  exact if data.RationalGood δ K h then
    if data.inverseNorm ^ 2 * h ≤ 1 then goodSmall data h K ε row negative pivot
    else goodLarge data h K ε row pivot
  else bad data normal h K ε pivot

/-- Case selection gives one canonical ordered list independent of the target. -/
noncomputable def discrepancySlabList {d : ℕ} (hd : 0 < d) (data : RationalAffineData d)
    (h K δ : ℚ) (normal : Fin d → ℚ) : List (DiscrepancySlab ℚ d) := by
  classical
  let ε := K * h ^ 2 / 4
  exact if data.RationalGood δ K h then
    if data.inverseNorm ^ 2 * h ≤ 1 then signedSlabList hd data h K ε
    else [maximalInverseSlab hd data h K ε]
  else [bad data normal h K ε (firstAbsMaxIndex hd normal)]

/-- The list needs at most two inequalities per row. -/
theorem length_discrepancySlabList_le {d : ℕ} (hd : 0 < d) (data : RationalAffineData d)
    (h K δ : ℚ) (normal : Fin d → ℚ) :
    (discrepancySlabList hd data h K δ normal).length ≤ 2 * d := by
  unfold discrepancySlabList
  split_ifs <;>
    simp only [signedSlabList, List.length_ofFn, List.length_cons, List.length_nil] <;> omega

/-- A signed row occurs at its prescribed zero-based position. -/
theorem goodSmall_mem_signedSlabList {d : ℕ} (hd : 0 < d) (data : RationalAffineData d)
    (h K ε : ℚ) (row pivot : Fin d) (negative : Bool)
    (hp : IsFirstAbsMax (signedInverseRow data row negative) pivot) :
    goodSmall data h K ε row negative pivot ∈ signedSlabList hd data h K ε := by
  let k : Fin (2 * d) := ⟨2 * row.val + if negative then 1 else 0, by
    have hr := row.isLt
    cases negative <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega⟩
  have hj : signedSlabRow k = row := by
    apply Fin.ext
    change (2 * row.val + if negative then 1 else 0) / 2 = row.val
    cases negative <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega
  have hn : decide (k.val % 2 = 1) = negative := by
    cases negative <;> simp [k]
  apply List.mem_ofFn.mpr
  refine ⟨k, ?_⟩
  dsimp only
  rw [hj, hn, firstAbsMaxIndex_eq hd _ pivot hp]

/-- Every listed inequality is ordered, has its first maximal pivot nonzero,
and bounds the pivot interval independently of the other coordinates. -/
theorem discrepancySlabList_width {d : ℕ} (hd : 0 < d) (data : RationalAffineData d)
    (h K δ : ℚ) (normal : Fin d → ℚ) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hK : 0 ≤ K)
    (hδ : δ ≤ K * h ^ 2 / 32) (hA : rationalRowSumMax data.linear ≤ K + 1)
    (hnorm : ¬data.RationalGood δ K h → (∀ i, |normal i| ≤ 1) ∧
      (∃ i, |normal i| = 1) ∧ (∑ i, |(normal ᵥ* data.linear) i|) ≤ 4 * d * (δ + K * h)) :
    ∀ S ∈ discrepancySlabList hd data h K δ normal,
      IsFirstAbsMax S.row S.pivot ∧ S.row S.pivot ≠ 0 ∧ S.lower ≤ S.upper ∧
      ∀ x : Fin d → ℝ, S.realCast.pivotUpper data.realValue x -
        S.realCast.pivotLower data.realValue x ≤ discrepancyWidthBound d (K : ℝ) (h : ℝ) := by
  classical
  let ε := K * h ^ 2 / 4
  have he : 0 ≤ ε := by dsimp [ε]; positivity
  have ha := data.inverseNorm_nonneg
  have hout : 0 ≤ goodOuterBound data h ε := by unfold goodOuterBound; positivity
  intro S hs
  change S ∈ (if data.RationalGood δ K h then
    if data.inverseNorm ^ 2 * h ≤ 1 then signedSlabList hd data h K ε
    else [maximalInverseSlab hd data h K ε]
    else [bad data normal h K ε (firstAbsMaxIndex hd normal)]) at hs
  split_ifs at hs with hg hsmall
  · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hs
    let row := signedSlabRow k
    let negative := decide (k.val % 2 = 1)
    let pivot := firstAbsMaxIndex hd (signedInverseRow data row negative)
    have hp := firstAbsMaxIndex_spec hd (signedInverseRow data row negative)
    refine ⟨hp, hp.ne_zero (signedInverseRow_ne_zero data hg.1 row negative), ?_, ?_⟩
    · change goodCutoff data h ε ≤ goodOuterBound data h ε
      unfold goodCutoff goodOuterBound
      nlinarith only [mul_nonneg ha he]
    · intro x
      exact goodSmall_width_le data hg.1 h K ε hh hK rfl
        (fun i => (rowSum_le_rationalRowSumMax data.linear i).trans hA)
        hsmall row pivot negative hp _ x
  · have heq := List.mem_singleton.mp hs
    subst S
    let row := firstAbsMaxIndex hd fun j => ∑ i, |rationalMatrixInverse data.linear j i|
    let pivot := firstAbsMaxIndex hd (rationalMatrixInverse data.linear row)
    have hj := firstAbsMaxIndex_spec hd fun j => ∑ i, |rationalMatrixInverse data.linear j i|
    have hp := firstAbsMaxIndex_spec hd (rationalMatrixInverse data.linear row)
    have hrow : rationalMatrixInverse data.linear row ≠ 0 := by
      simpa only [rationalMatrixInverse_eq_inv] using inverseRow_ne_zero data.linear hg.1 row
    refine ⟨hp, hp.ne_zero hrow, ?_, ?_⟩
    · change -goodOuterBound data h ε ≤ goodOuterBound data h ε
      linarith only [hout]
    · intro x
      exact goodLarge_width_le data hg.1 h K ε hh hh1 hK rfl (lt_of_not_ge hsmall)
        row pivot hj hp _ x
  · have heq := List.mem_singleton.mp hs
    subst S
    let pivot := firstAbsMaxIndex hd normal
    obtain ⟨hv, ⟨i, hi⟩, hrow⟩ := hnorm hg
    have hp := firstAbsMaxIndex_spec hd normal
    have hp1 : |normal pivot| = 1 := le_antisymm (hv _) (hi ▸ hp.1 i)
    have hp0 : normal pivot ≠ 0 := by
      intro hzero
      simp [hzero] at hp1
    refine ⟨hp, hp0, ?_, ?_⟩
    · change -badTolerance data.linear normal h ε ≤ badTolerance data.linear normal h ε
      have ht : 0 ≤ badTolerance data.linear normal h ε := by
        unfold badTolerance
        exact add_nonneg
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => abs_nonneg _))
          (mul_nonneg he (Finset.sum_nonneg fun _ _ => abs_nonneg _))
      linarith only [ht]
    · intro x
      exact bad_width_le data normal h K δ ε hh hh1 hK rfl hδ hv hrow pivot hp1 _ x

/-- The ordered list covers every outer point failing the lower witness test. -/
theorem discrepancySlabList_covers {d : ℕ} (hd : 0 < d) (data : RationalAffineData d)
    (h K δ : ℚ) (normal : Fin d → ℚ) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hK : 0 ≤ K)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ K * h ^ 2 / 32) (hA : rationalRowSumMax data.linear ≤ K + 1)
    (hnorm : ¬data.RationalGood δ K h → (∀ i, |normal i| ≤ 1) ∧
      (∃ i, |normal i| = 1) ∧ (∑ i, |(normal ᵥ* data.linear) i|) ≤ 4 * d * (δ + K * h))
    (t : Fin d → ℝ)
    (hgood : ∀ hg : data.RationalGood δ K h,
      t ∈ inverseBox data.realValue (data.realEquiv hg.1) ((h : ℝ) / 2) ((K * h ^ 2 / 4 : ℚ) : ℝ) ∧
        t ∉ innerSet data.realValue (data.realEquiv hg.1) ((h : ℝ) / 2) ((K * h ^ 2 / 4 : ℚ) : ℝ))
    (hbad : ¬data.RationalGood δ K h →
      t ∈ slabBox data.realValue (fun i => (normal i : ℝ))
        ((((K + 1) * (h / 2) + K * h ^ 2 / 4 : ℚ)) : ℝ)
        (badTolerance data.linear normal h (K * h ^ 2 / 4) : ℝ)) :
    ∃ S ∈ discrepancySlabList hd data h K δ normal, t ∈ S.realCast.region data.realValue := by
  classical
  let ε := K * h ^ 2 / 4
  by_cases hg : data.RationalGood δ K h
  · obtain ⟨hout, hin⟩ := hgood hg
    obtain ⟨row, negative, pivot, hp, _hnz, _ho, hmax, hmem, _hw⟩ :=
      exists_good_discrepancy_slab hd data hg.1 h K δ ε hh hh1 hK hδ0 rfl hg.2 hA hout hin
    by_cases hsmall : data.inverseNorm ^ 2 * h ≤ 1
    · rw [ite_eq_left hsmall] at hmem hp
      exact ⟨goodSmall data h K ε row negative pivot, by
        simp only [discrepancySlabList, ite_eq_left hg, ite_eq_left hsmall]
        exact goodSmall_mem_signedSlabList hd data h K ε row pivot negative hp, hmem⟩
    · rw [ite_eq_right hsmall] at hmem hp
      have hrow := firstAbsMaxIndex_eq hd _ row (hmax hsmall)
      have hpiv := firstAbsMaxIndex_eq hd (rationalMatrixInverse data.linear row) pivot hp
      exact ⟨maximalInverseSlab hd data h K ε, by
        simp only [discrepancySlabList, ite_eq_left hg, ite_eq_right hsmall,
          List.mem_singleton, ε], by
        simpa only [maximalInverseSlab, hrow, hpiv] using hmem⟩
  · obtain ⟨hv, hunit, hrow⟩ := hnorm hg
    obtain ⟨pivot, hp, _hu, _ho, hmem, _hw⟩ := exists_bad_discrepancy_slab hd data
      normal h K δ ε hh hh1 hK rfl hδ hv hunit hrow (hbad hg)
    have hpiv := firstAbsMaxIndex_eq hd _ pivot hp
    exact ⟨bad data normal h K ε pivot, by
      simp only [discrepancySlabList, ite_eq_right hg, hpiv, List.mem_singleton, ε], hmem⟩

end CubeCovers
