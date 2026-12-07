import SchubertSandwich.Permanents.Interval

/-! # Endpoints of nonempty interval rows -/

namespace Sandwich

open Permanents

/-- The first and last allowed column of every row. -/
structure IntervalEndpoints (k : ℕ) where
  /-- The first allowed column of a row. -/
  first : Fin k → Fin k
  /-- The last allowed column of a row. -/
  last : Fin k → Fin k
  /-- Every row starts at or before its last column. -/
  first_le_last : ∀ i, first i ≤ last i

/-- The allowed columns of a nonempty interval row are exactly the columns between its endpoints. -/
noncomputable def intervalEndpoints {k : ℕ} (A : Matrix (Fin k) (Fin k) Bool)
    (nonempty : ∀ i, ∃ j, A i j = true) : IntervalEndpoints k where
  first i := (Finset.univ.filter fun j => A i j = true).min' (by
    simpa only [Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and] using nonempty i)
  last i := (Finset.univ.filter fun j => A i j = true).max' (by
    simpa only [Finset.Nonempty, Finset.mem_filter, Finset.mem_univ, true_and] using nonempty i)
  first_le_last i := Finset.min'_le _ _ (Finset.max'_mem _ _)

/-- The first and last columns recover the given interval row exactly. -/
theorem intervalEndpoints_iff {k : ℕ} {A : Matrix (Fin k) (Fin k) Bool}
    (hinterval : IsIntervalMatrix A) (hnonempty : ∀ i, ∃ j, A i j = true) (i j : Fin k) :
    A i j = true ↔
      (intervalEndpoints A hnonempty).first i ≤ j ∧ j ≤ (intervalEndpoints A hnonempty).last i := by
  let choices : Finset (Fin k) := Finset.univ.filter fun j => A i j = true
  have hc : choices.Nonempty := by simpa only [choices, Finset.Nonempty, Finset.mem_filter,
    Finset.mem_univ, true_and] using hnonempty i
  change A i j = true ↔ choices.min' hc ≤ j ∧ j ≤ choices.max' hc
  have hmem (j : Fin k) : j ∈ choices ↔ A i j = true := by
    simp only [choices, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hj
    exact ⟨choices.min'_le j ((hmem j).mpr hj), choices.le_max' j ((hmem j).mpr hj)⟩
  · rintro ⟨hstart, hend⟩
    exact hinterval i _ j _ hstart hend
      ((hmem _).mp (choices.min'_mem hc)) ((hmem _).mp (choices.max'_mem hc))

end Sandwich
