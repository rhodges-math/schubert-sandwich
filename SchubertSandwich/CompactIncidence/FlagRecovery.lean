import SchubertSandwich.CompactIncidence.BruhatFactorization
import SchubertSandwich.FlagVarieties.Charts.AdjacentStep
import SchubertSandwich.SchubertIntersections.FlagStepRecovery

/-! # The flag before a final adjacent rotation

The final rotation changes only the middle step. The ascent rank conditions
recover the previous middle step from the next and preceding steps, so equality
of the final flags implies equality of the penultimate flags.
-/

noncomputable section

namespace CompactIncidence

open FlagVarieties FlagVarieties.Foundations SchubertIntersections Schubert.FinPermutation

/-- An adjacent rotation leaves every flag step except its middle step unchanged. -/
theorem diskRotationFlag_step {n : ℕ} (g : Matrix.GeneralLinearGroup (Fin n) ℂ)
    (a : Fin (n - 1)) (z : ℂ) (j : Fin (n + 1)) (hj : j.val ≠ a.val + 1) :
    ((matrixFlag (g * diskRotationUnit a z).val
      ((Matrix.isUnit_iff_isUnit_det _).mp (g * diskRotationUnit a z).isUnit)).step j).toSubmodule =
      ((matrixFlag g.val ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)).step j).toSubmodule := by
  apply matrixFlag_mul_adjacent_step g.val (diskRotation a z)
    ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)
    ((Matrix.isUnit_iff_isUnit_det _).mp (diskRotationUnit a z).isUnit)
    (adjacentPositionOfIndex a) ?_ j hj
  intro i k hik
  simpa only [Fin.ext_iff, adjacentPositionOfIndex, AdjacentPosition.right] using
    diskRotation_support a z i k hik

/-- The final flag recovers the middle step before an ascending adjacent rotation. -/
theorem diskRotationFlag_recover {n : ℕ} (τ : Equiv.Perm (Fin n))
    (g : Matrix.GeneralLinearGroup (Fin n) ℂ) (a : Fin (n - 1))
    (ha : τ (adjacentPositionOfIndex a).left < τ (adjacentPositionOfIndex a).right)
    (hg : matrixFlag g.val ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit) ∈
      Set.range (cellFlag (R := ℂ) τ)) (z : ℂ) :
    let pos := adjacentPositionOfIndex a
    let F := matrixFlag g.val ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit)
    let G := matrixFlag (g * diskRotationUnit a z).val
      ((Matrix.isUnit_iff_isUnit_det _).mp (g * diskRotationUnit a z).isUnit)
    (F.step pos.left.succ).toSubmodule =
      (G.step pos.left.castSucc).toSubmodule ⊔
        ((G.step pos.right.succ).toSubmodule ⊓ stdSpan ℂ n ((τ pos.left).val + 1)) := by
  dsimp only
  obtain ⟨x, hx⟩ := hg
  have hrec := cellFlag_recover_step τ x (adjacentPositionOfIndex a) ha
  rw [hx] at hrec
  have hprev : (adjacentPositionOfIndex a).left.castSucc.val ≠ a.val + 1 := by
    change a.val ≠ a.val + 1
    omega
  have hnext : (adjacentPositionOfIndex a).right.succ.val ≠ a.val + 1 := by
    change a.val + 1 + 1 ≠ a.val + 1
    omega
  rw [diskRotationFlag_step g a z _ hprev, diskRotationFlag_step g a z _ hnext]
  exact hrec

/-- The penultimate flag is uniquely determined by a final flag at an adjacent ascent. -/
theorem penultimateFlag_eq {n : ℕ} (τ : Equiv.Perm (Fin n))
    (g h : Matrix.GeneralLinearGroup (Fin n) ℂ) (a : Fin (n - 1))
    (ha : τ (adjacentPositionOfIndex a).left < τ (adjacentPositionOfIndex a).right)
    (hg : matrixFlag g.val ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit) ∈
      Set.range (cellFlag (R := ℂ) τ))
    (hh : matrixFlag h.val ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit) ∈
      Set.range (cellFlag (R := ℂ) τ)) (z t : ℂ)
    (heq : matrixFlag (g * diskRotationUnit a z).val
        ((Matrix.isUnit_iff_isUnit_det _).mp (g * diskRotationUnit a z).isUnit) =
      matrixFlag (h * diskRotationUnit a t).val
        ((Matrix.isUnit_iff_isUnit_det _).mp (h * diskRotationUnit a t).isUnit)) :
    matrixFlag g.val ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit) =
      matrixFlag h.val ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit) := by
  apply RingFlag.ext
  intro j
  by_cases hj : j.val = a.val + 1
  · have hj' : j = (adjacentPositionOfIndex a).left.succ := Fin.ext hj
    rw [hj', diskRotationFlag_recover τ g a ha hg z,
      diskRotationFlag_recover τ h a ha hh t, heq]
  · exact (diskRotationFlag_step g a z j hj).symm.trans
      ((congrArg (fun F : CoordinateFlag ℂ n => (F.step j).toSubmodule) heq).trans
        (diskRotationFlag_step h a t j hj))

end CompactIncidence
