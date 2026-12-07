import SchubertSandwich.Paper.IntervalEndpoints
import SchubertSandwich.Permanents.IntervalEncoding

/-! # Correspondence between encoded row scans and interval endpoints -/

namespace Sandwich

open LinearProgramming Permanents

private theorem firstIdx_eq_of_minimum {P : ℕ → Prop} [DecidablePred P] {u n : ℕ}
    (hu : u < n) (hp : P u) (hmin : ∀ j < n, P j → u ≤ j) :
    firstIdx P n = u := by
  have hlt : firstIdx P n < n := firstIdx_lt_iff.mpr ⟨u, hu, hp⟩
  apply le_antisymm
  · exact le_of_not_gt (fun h => not_of_lt_firstIdx h hp)
  · exact hmin _ hlt (firstIdx_spec hlt)

/-- Scanning an encoded nonempty row forwards finds the first endpoint of that row. -/
theorem matrixRowFirst_eq_intervalFirst (code : List Bool)
    (hnonempty : ∀ i, ∃ j, matrixEntries code (matrixOrder code) i j = true)
    (row : Fin (matrixOrder code)) :
    matrixRowFirst code row.val =
      ((intervalEndpoints (matrixEntries code (matrixOrder code)) hnonempty).first row).val := by
  let candidates := Finset.univ.filter (fun j : Fin (matrixOrder code) =>
    matrixBit code row.val j.val = true)
  have hn : candidates.Nonempty := by
    obtain ⟨j, hj⟩ := hnonempty row
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let first := candidates.min' hn
  have hfirst := Finset.mem_filter.mp (candidates.min'_mem hn)
  unfold matrixRowFirst
  change firstIdx (fun j => matrixBit code row.val j = true) (matrixOrder code) = first.val
  apply firstIdx_eq_of_minimum first.isLt hfirst.2
  intro j hj hb
  exact candidates.min'_le ⟨j, hj⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)

/-- Scanning an encoded nonempty row backwards finds the last endpoint of that row. -/
theorem matrixRowLast_eq_intervalLast (code : List Bool)
    (hnonempty : ∀ i, ∃ j, matrixEntries code (matrixOrder code) i j = true)
    (row : Fin (matrixOrder code)) :
    matrixRowLast code row.val =
      ((intervalEndpoints (matrixEntries code (matrixOrder code)) hnonempty).last row).val := by
  let candidates := Finset.univ.filter (fun j : Fin (matrixOrder code) =>
    matrixBit code row.val j.val = true)
  have hn : candidates.Nonempty := by
    obtain ⟨j, hj⟩ := hnonempty row
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let last := candidates.max' hn
  let n := matrixOrder code
  have hlast : last.val < n := last.isLt
  have hbit := (Finset.mem_filter.mp (candidates.max'_mem hn)).2
  have hrev : firstIdx (fun j => matrixBit code row.val (n - 1 - j) = true) n =
      n - 1 - last.val := by
    apply firstIdx_eq_of_minimum (by omega)
    · rwa [show n - 1 - (n - 1 - last.val) = last.val by omega]
    · intro j hj hjbit
      have hc : n - 1 - j < n := by omega
      have he : n - 1 - j ≤ last.val :=
        candidates.le_max' ⟨n - 1 - j, hc⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjbit⟩)
      omega
  unfold matrixRowLast
  change n - 1 - firstIdx (fun j => matrixBit code row.val (n - 1 - j) = true) n = last.val
  rw [hrev]
  omega

end Sandwich
