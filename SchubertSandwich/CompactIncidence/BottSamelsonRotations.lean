import SchubertSandwich.SchubertIntersections.BottSamelsonLine
import SchubertSandwich.CompactIncidence.FlagRecovery
import SchubertSandwich.CompactIncidence.RotationFlagRatio
import SchubertSandwich.RationalRotations.Projective

/-! # Disk rotations realize the projective replacement line

The first rotation column realizes every homogeneous line in its two-dimensional block.
Finite coordinates use the open disk and the remaining line is obtained on the unit circle.
-/

noncomputable section

namespace CompactIncidence

open FlagVarieties FlagVarieties.Foundations SchubertIntersections Schubert.FinPermutation
open RationalRotations
open scoped Classical

/-- Every nonzero homogeneous coordinate pair is proportional to a closed-disk rotation column. -/
theorem exists_rotationColumn_scale (α β : ℂ) (hne : α ≠ 0 ∨ β ≠ 0) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ ∃ c : ℂ, c ≠ 0 ∧
      rotationBlock z 0 0 = c * α ∧ rotationBlock z 1 0 = c * β := by
  by_cases hα : α = 0
  · subst α
    have hβ : β ≠ 0 := hne.resolve_left (by simp)
    refine ⟨1, by norm_num, β⁻¹, inv_ne_zero hβ, ?_, ?_⟩
    · norm_num [rotationBlock, rotationDenom]
    · norm_num [rotationBlock, rotationDenom, inv_mul_cancel₀ hβ]
  · obtain ⟨z, hz, heq⟩ := projectiveParameter_surjective
      (show β / α ∈ (Set.univ : Set ℂ) from Set.mem_univ _)
    have htop := rotationBlock_upper_ne_zero hz
    have hratio : rotationBlock z 1 0 / rotationBlock z 0 0 = β / α := by
      change diskColumnRatio z = _
      rw [diskColumnRatio_eq]
      simpa only [projectiveParameter, Complex.ofReal_sub, Complex.ofReal_one] using heq
    refine ⟨z, hz.le, rotationBlock z 0 0 / α, div_ne_zero htop hα, ?_, ?_⟩
    · exact (div_mul_cancel₀ _ hα).symm
    · calc
        rotationBlock z 1 0 = (β / α) * rotationBlock z 0 0 := (div_eq_iff htop).mp hratio
        _ = (rotationBlock z 0 0 / α) * β := by ring

/-- Every middle-step replacement of the standard flag is attained by one closed disk. -/
theorem exists_diskRotation_standard_step {n : ℕ} (a : Fin (n - 1))
    (G : CoordinateFlag ℂ n) (hG : FlagStepRelated a (FlagScheme.standardRingFlag n ℂ) G) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧
      matrixFlag (diskRotation a z)
        ((Matrix.isUnit_iff_isUnit_det _).mp (diskRotationUnit a z).isUnit) = G := by
  let pos := adjacentPositionOfIndex a
  let W := (G.step pos.left.succ).toSubmodule
  have hloEq : (G.step pos.left.castSucc).toSubmodule = stdSpan ℂ n pos.left.val :=
    hG pos.left.castSucc (by change a.val ≠ a.val + 1; omega)
  have hhiEq : (G.step pos.right.succ).toSubmodule = stdSpan ℂ n (pos.right.val + 1) :=
    hG pos.right.succ (by change a.val + 1 + 1 ≠ a.val + 1; omega)
  have hlo : stdSpan ℂ n pos.left.val ≤ W := by
    rw [← hloEq]
    exact G.step_le_step (by change pos.left.val ≤ pos.left.val + 1; omega)
  have hhi : W ≤ stdSpan ℂ n (pos.right.val + 1) := by
    rw [← hhiEq]
    apply G.step_le_step
    change pos.left.val + 1 ≤ pos.right.val + 1
    have ha := pos.right_val
    omega
  have hdim : Module.finrank ℂ W = pos.left.val + 1 :=
    RingFlag.field_step_finrank G pos.left.succ
  obtain ⟨α, β, hnonzero, hvector⟩ := exists_adjacent_plane_vector pos W hlo hhi hdim
  obtain ⟨z, hz, c, _, htop, hbottom⟩ := exists_rotationColumn_scale α β hnonzero
  let H := matrixFlag (diskRotation a z)
    ((Matrix.isUnit_iff_isUnit_det _).mp (diskRotationUnit a z).isUnit)
  have hleft : adjacentEmbedding a 0 = pos.left := by apply Fin.ext; rfl
  have hright : adjacentEmbedding a 1 = pos.right := by apply Fin.ext; rfl
  have hcolumn : (fun i => diskRotation a z i pos.left) ∈ W := by
    rw [← hleft, diskRotation_firstColumn, hleft, hright, htop, hbottom]
    simpa only [smul_add, smul_smul] using W.smul_mem c hvector
  have hle : (H.step pos.left.succ).toSubmodule ≤ W := by
    rw [matrixFlag_step, stdSpan, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    rw [Matrix.toLin'_apply, Pi.basisFun_apply, Matrix.mulVec_single_one]
    by_cases hkl : k = pos.left
    · subst k
      exact hcolumn
    · have hkval : k.val < a.val := by
        have hkne : k.val ≠ pos.left.val := fun h => hkl (Fin.ext h)
        change k.val < pos.left.val + 1 at hk
        change k.val < pos.left.val
        omega
      have hkout : k ∉ Set.range (adjacentEmbedding a) := by
        rw [adjacentEmbedding_mem_range_iff]
        omega
      have hcol : Matrix.col (diskRotation a z) k = Pi.single k 1 := by
        ext i
        rw [Matrix.col_apply, diskRotation, blockEmbed_apply_not_mem_right _ _ i hkout]
        simp [Pi.single_apply, eq_comm]
      rw [hcol]
      apply hlo
      apply mem_stdSpan_iff.mpr
      intro i hi
      have hik : i ≠ k := by intro h; subst i; change a.val ≤ k.val at hi; omega
      simp [hik]
  have hmiddle : (H.step pos.left.succ).toSubmodule = W := by
    apply Submodule.eq_of_le_of_finrank_eq hle
    rw [RingFlag.field_step_finrank, hdim]
    rfl
  have hkeep : FlagStepRelated a (FlagScheme.standardRingFlag n ℂ) H := by
    intro j hj
    rw [standardRingFlag_eq_matrixFlag]
    simpa only [one_mul, Units.val_one, coe_diskRotationUnit, H] using
      diskRotationFlag_step (1 : Matrix.GeneralLinearGroup (Fin n) ℂ) a z j hj
  refine ⟨z, hz, ?_⟩
  apply RingFlag.ext
  intro j
  by_cases hj : j.val = a.val + 1
  · have hjeq : j = pos.left.succ := Fin.ext hj
    subst j
    exact hmiddle
  · exact (hkeep j hj).trans (hG j hj).symm

end CompactIncidence
