import SchubertSandwich.RationalRotations.Bruhat

/-!
# The finite projective-line chart of the disk rotation

The first-column ratio maps the open unit disk bijectively onto the finite
affine line. It is the reciprocal of the signed Bruhat parameter away from
zero; the zero disk parameter gives zero in this chart. The unit circle gives
the remaining projective line through a zero first diagonal entry.
-/

noncomputable section

namespace RationalRotations

/-- The finite first-column ratio of a disk rotation. -/
def projectiveParameter (z : ℂ) : ℂ := 2 * z / (1 - (Complex.normSq z : ℂ))

/-- The finite chart sends the zero disk parameter to zero. -/
@[simp] theorem projectiveParameter_zero : projectiveParameter 0 = 0 := by
  simp only [projectiveParameter, Complex.normSq_zero, Complex.ofReal_zero,
    sub_zero, mul_zero, zero_div]

/-- The finite chart and signed open-Bruhat chart have reciprocal coordinates. -/
theorem projectiveParameter_eq_bruhat_inv (z : ℂ) :
    projectiveParameter z = (bruhatParameter z)⁻¹ := by
  simp only [projectiveParameter, bruhatParameter, inv_div]

/-- A punctured open disk point has a nonzero signed Bruhat parameter. -/
theorem bruhatParameter_ne_zero_of_norm_lt_one {z : ℂ} (hz : z ≠ 0) (hbound : ‖z‖ < 1) :
    bruhatParameter z ≠ 0 := by
  have hnormSq : Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  have hnum : (1 - (Complex.normSq z : ℂ)) ≠ 0 := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_one] using
      Complex.ofReal_ne_zero.mpr (ne_of_gt (sub_pos.mpr hnormSq))
  exact div_ne_zero hnum (mul_ne_zero (by norm_num) hz)

/-- On the open disk the finite chart vanishes precisely at the zero parameter. -/
theorem projectiveParameter_eq_zero_iff {z : ℂ} (hz : ‖z‖ < 1) :
    projectiveParameter z = 0 ↔ z = 0 := by
  constructor
  · intro hzero
    by_contra hne
    rw [projectiveParameter_eq_bruhat_inv] at hzero
    exact (inv_ne_zero (bruhatParameter_ne_zero_of_norm_lt_one hne hz)) hzero
  · intro hzero
    rw [hzero, projectiveParameter_zero]

/-- The finite first-column ratio is injective on the entire open unit disk. -/
theorem projectiveParameter_injective :
    Set.InjOn projectiveParameter {z : ℂ | ‖z‖ < 1} := by
  intro z hz t ht heq
  by_cases hz0 : z = 0
  · subst z
    have ht0 : t = 0 := (projectiveParameter_eq_zero_iff ht).mp
      (heq.symm.trans projectiveParameter_zero)
    exact ht0.symm
  · by_cases ht0 : t = 0
    · subst t
      exact (hz0 ((projectiveParameter_eq_zero_iff hz).mp
        (heq.trans projectiveParameter_zero))).elim
    · apply bruhatParameter_injective ⟨norm_pos_iff.mpr hz0, hz⟩ ⟨norm_pos_iff.mpr ht0, ht⟩
      apply inv_injective
      simpa only [projectiveParameter_eq_bruhat_inv] using heq

/-- Every finite affine coordinate is attained by the open unit disk. -/
theorem projectiveParameter_surjective :
    Set.SurjOn projectiveParameter {z : ℂ | ‖z‖ < 1} Set.univ := by
  intro t _
  by_cases ht : t = 0
  · subst t
    exact ⟨0, by norm_num, projectiveParameter_zero⟩
  · refine ⟨bruhatDisk t⁻¹, (bruhatDisk_mem_punctured (inv_ne_zero ht)).2, ?_⟩
    rw [projectiveParameter_eq_bruhat_inv, bruhatParameter_bruhatDisk, inv_inv]

/-- The finite first-column ratio identifies the open unit disk bijectively with the affine line. -/
theorem projectiveParameter_bijective :
    Set.BijOn projectiveParameter {z : ℂ | ‖z‖ < 1} Set.univ :=
  ⟨fun _ _ => Set.mem_univ _, projectiveParameter_injective, projectiveParameter_surjective⟩

/-- The unit circle gives the remaining projective line in the first column
of the rotation block. -/
theorem rotationBlock_unit_circle_first_column {z : ℂ} (hz : ‖z‖ = 1) :
    rotationBlock z 0 0 = 0 ∧ rotationBlock z 1 0 ≠ 0 := by
  have hnormSq : Complex.normSq z = 1 := by
    rw [Complex.normSq_eq_norm_sq, hz, one_pow]
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  constructor
  · norm_num [rotationBlock, rotationDenom, hnormSq]
  · change (2 * z) / (rotationDenom z : ℂ) ≠ 0
    exact div_ne_zero (mul_ne_zero (by norm_num) hz0)
      (Complex.ofReal_ne_zero.mpr (ne_of_gt (rotationDenom_pos z)))

end RationalRotations
