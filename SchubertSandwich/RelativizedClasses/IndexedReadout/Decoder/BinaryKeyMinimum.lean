import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.BinaryKeyScan
import Mathlib.Data.List.MinMax

/-! # Correctness of the minimum scan on finite selected keys -/

namespace RelativizedClasses

open Complexity Encodings LinearProgramming

private theorem loopN_minimum_of_le (key : ℕ → ℕ) (active : ℕ → Prop)
    [DecidablePred active] {m count init : ℕ} (hinit : m ≤ init)
    (hkey : ∀ i < count, active i → m ≤ key i) :
    m ≤ loopN (fun i v => if active i then min (key i) v else v) count init := by
  induction count with
  | zero => exact hinit
  | succ count ih =>
    have hlo := ih (fun i hi => hkey i (hi.trans (Nat.lt_succ_self _)))
    rw [loopN_succ]
    split
    · rename_i h
      exact le_min (hkey count (Nat.lt_succ_self _) h) hlo
    · exact hlo

private theorem loopN_minimum_le_key (key : ℕ → ℕ) (active : ℕ → Prop)
    [DecidablePred active] {i count init : ℕ} (hi : i < count) (ha : active i) :
    loopN (fun j v => if active j then min (key j) v else v) count init ≤ key i := by
  induction count with
  | zero => omega
  | succ count ih =>
    rw [loopN_succ]
    by_cases eq : i = count
    · subst i
      rw [ite_eq_left ha]
      exact min_le_left _ _
    · have hlt : i < count := by omega
      split
      · exact (min_le_right _ _).trans (ih hlt)
      · exact ih hlt

/-- A listed minimum is exactly the unsigned scan result when the words and initial bound fit. -/
theorem binaryKeyScan_eq_min {width count : ℕ} (key : ℕ → List Bool) (active : ℕ → Prop)
    [DecidablePred active] (init : List Bool) (hinit : init.length ≤ width)
    (hkey : ∀ i < count, (key i).length ≤ width) {m : ℕ}
    (hminimum : (((List.finRange count).filter fun i => decide (active i.val)).map
      fun i => Nat.fromBitsLE (key i.val)).min? = some m)
    (hbound : m ≤ Nat.fromBitsLE init) :
    Nat.fromBitsLE (binaryKeyScan width count key active init) = m := by
  rw [fromBitsLE_binaryKeyScan _ _ _ _ _ hinit hkey]
  obtain ⟨i, himem, hval⟩ := List.mem_map.mp (List.min?_mem hminimum)
  have ha := of_decide_eq_true (List.mem_filter.mp himem).2
  refine le_antisymm ?_ (loopN_minimum_of_le _ active hbound fun j hj hActive => ?_)
  · rw [← hval]
    exact loopN_minimum_le_key _ active i.isLt ha
  · exact (List.min?_eq_some_iff.mp hminimum).2 _ (List.mem_map.mpr
      ⟨⟨j, hj⟩, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hActive⟩, rfl⟩)

end RelativizedClasses
