import SchubertSandwich.Paper.PieriNaturalRead
import SchubertSandwich.Paper.PieriCycleTarget

/-! # Correctness of the executable target permutation

The local successor formula agrees with the marked target cycle at every job position.
All dummy positions lie outside that cycle and keep their initial values.
-/

namespace Sandwich

open Permanents

/-- The total natural successor reader equals the finite target permutation. -/
theorem pieriNaturalTarget_eq {m : ℕ} (a : AllocationIntervals m) (left right : ℕ → ℕ)
    (hleft : ∀ job : Fin (2 * m), left job.val = (a.left job).val)
    (hright : ∀ job : Fin (2 * m), right job.val = (a.right job).val)
    (row : Fin (pieriRank m)) :
    pieriNaturalTarget m left right row.val = (pieriTarget a row).val := by
  rw [pieriNaturalTarget, pieriNaturalInitial_eq a left right hleft hright]
  obtain ⟨event, rfl⟩ := (pieriNumbering a).surjective row
  rw [pieriInitial_at_event]
  rcases event with ⟨job, tag⟩ | (final | dummy)
  · rw [pieriEventValues_job]
    have hi := job.isLt
    have hmarked : 3 * job.val + tag.val < 3 * (2 * m) := by have := tag.isLt; omega
    simp only [pieriNaturalTargetValue, hmarked, ↓reduceIte]
    fin_cases tag
    · change _ = (pieriTarget a (pieriOpening a job)).val
      rw [pieriTarget_opening]
      simp
    · change _ = (pieriTarget a (pieriIntermediate a job)).val
      rw [pieriTarget_intermediate]
      have hmod : (3 * job.val + 1) % 3 ≠ 2 := by omega
      simp only [hmod, ↓reduceIte]
    · change _ = (pieriTarget a (pieriClosing a job)).val
      rw [pieriTarget_closing]
      have hmod : (3 * job.val + 2) % 3 = 2 := by omega
      simp only [hmod, ↓reduceIte]
      omega
  · have hfinal : final = 0 := Fin.ext (by have := final.isLt; omega)
    subst final
    rw [pieriEventValues_final]
    change _ = (pieriTarget a (pieriFinal a)).val
    rw [pieriTarget_final]
    simp [pieriNaturalTargetValue]
  · rw [pieriTarget_dummy]
    rcases dummy with ⟨site, tag⟩ | ⟨job, tag⟩
    · rw [pieriEventValues_site]
      have hgt : 3 * (2 * m) < 3 * (2 * m) + 1 + 3 * site.val + tag.val := by omega
      simp only [pieriNaturalTargetValue, not_lt.mpr hgt.le, ne_of_gt hgt, ↓reduceIte]
    · rw [pieriEventValues_tail]
      have hgt : 3 * (2 * m) <
          3 * (2 * m) + 1 + 3 * m + 3 * job.val + tag.val := by omega
      simp only [pieriNaturalTargetValue, not_lt.mpr hgt.le, ne_of_gt hgt, ↓reduceIte]

end Sandwich
