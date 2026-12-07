import SchubertSandwich.Paper.ConditionalBox.ChartNormals
import SchubertSandwich.Paper.ConditionalTargetDigits

/-! # Compact magnitude bins for admissible normals -/

noncomputable section
namespace Sandwich

open Set

/-- The magnitude interval for a digit of the normal, with zero in the last bin. -/
def targetMagnitudeBin (b K m : ℕ) : Set ℝ :=
  Icc (if m < K then targetRadix b ^ (m + 1) else 0) (targetRadix b ^ m)

/-- The interval-membership and inequality forms impose the same restrictions. -/
theorem targetNormalBins_interval_iff {d b K : ℕ} (η : Fin d → ℝ) (m : Fin d → Fin (K + 1)) :
    TargetNormalBins b K η m ↔
      (∀ i, |η i| ∈ targetMagnitudeBin b K (m i).val) ∧ ∃ i, (m i).val = 0 := by
  unfold TargetNormalBins
  refine and_congr_left ?_
  intro _
  refine forall_congr' fun i => ?_
  by_cases hi : (m i).val < K
  · rw [targetMagnitudeBin, ite_eq_left hi]
    simp only [mem_Icc, hi, true_implies, and_comm]
  · rw [targetMagnitudeBin, ite_eq_right hi]
    simp only [mem_Icc, hi, false_implies, and_true, abs_nonneg, true_and]

/-- A unit admissible normal on the selected box or face has compact bins for
all its coordinates, with at least one coordinate in bin zero. -/
theorem targetAdmissibleNormalBins_spec {n b K : ℕ} (hb : 0 < b) (c : TargetChart n)
    [DecidableEq c.Free] {f : (c.Free → ℝ) → Fin (2 * (n * n)) → ℝ}
    {x : c.Free → ℝ} {τ : ℝ} {η : Fin (2 * (n * n)) → ℝ}
    (hη : c.AdmissibleNormal f x τ η) :
    ∃ m : Fin (2 * (n * n)) → Fin (K + 1),
      (∀ i, |η i| ∈ targetMagnitudeBin b K (m i).val) ∧ ∃ i, (m i).val = 0 := by
  obtain ⟨hle, hmax⟩ := (targetNormal_norm_eq_one_iff η).mp hη.1
  obtain ⟨m, hm⟩ := targetNormalBinsExist_spec hb η hle hmax (K := K)
  exact ⟨m, (targetNormalBins_interval_iff η m).mp hm⟩

end Sandwich
