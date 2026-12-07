import SchubertSandwich.Paper.ConditionalBox.BoxMap
import SchubertSandwich.Paper.ConditionalBox.ChartNormals

/-! # Left derivative rows in the full sign-box coordinates -/

noncomputable section

namespace Sandwich

open Schubert.FinPermutation

local notation "d[" n "]" => (2 * (n * n))

/-- The left derivative row on all full-box coordinates satisfies the square-root bound. -/
theorem TargetChart.AdmissibleNormal.box_full_norm {n : ℕ} (c : TargetChart n)
    [Fintype c.Free] [DecidableEq c.Free] (hface : c.face = none)
    (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v)
    {x : c.Free → ℝ} {τ : ℝ} (hτ : 0 ≤ τ) {η : Fin d[n] → ℝ}
    (h : c.AdmissibleNormal (c.map u v w bal) x τ η) :
    ‖η‖ = 1 ∧
      ‖chartNormalEntry (targetBoxMap c.negative u v w bal) (c.coordinate x) η‖ ≤
        Real.sqrt (↑(d[n] : ℕ) : ℝ) * τ := by
  obtain ⟨hη, hrow, -⟩ := TargetChart.AdmissibleNormal.full_norm c hface hτ h
  refine ⟨hη, (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_⟩
  intro i
  let j : c.Free := ⟨i, by simp [hface]⟩
  have he : chartNormalEntry (c.map u v w bal) x η j =
      chartNormalEntry (targetBoxMap c.negative u v w bal) (c.coordinate x) η i := by
    unfold chartNormalEntry
    rw [c.map_derivative_eq_boxMap u v w bal x j]
  rw [← he]
  exact (norm_le_pi_norm (chartNormalEntry (c.map u v w bal) x η) j).trans hrow

/-- All free full-box columns at the chosen radial face pair to zero with
its unit infinity normal. -/
theorem TargetChart.AdmissibleNormal.box_face_zero {n : ℕ} (c : TargetChart n)
    [DecidableEq c.Free] {face} (hface : c.face = some face)
    (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v)
    {x : c.Free → ℝ} {τ : ℝ} {η : Fin d[n] → ℝ}
    (h : c.AdmissibleNormal (c.map u v w bal) x τ η) :
    ‖η‖ = 1 ∧
      ∀ j : c.Free, chartNormalEntry (targetBoxMap c.negative u v w bal) (c.coordinate x)
        η j.val = 0 := by
  obtain ⟨hη, hrow⟩ := TargetChart.AdmissibleNormal.face_zero c hface h
  refine ⟨hη, fun j => ?_⟩
  have he : chartNormalEntry (c.map u v w bal) x η j =
      chartNormalEntry (targetBoxMap c.negative u v w bal) (c.coordinate x) η j.val := by
    unfold chartNormalEntry
    rw [c.map_derivative_eq_boxMap u v w bal x j]
  rw [← he]
  exact congrFun hrow j

end Sandwich
