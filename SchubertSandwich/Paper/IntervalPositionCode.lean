import SchubertSandwich.Paper.IntervalEndpointCode
import SchubertSandwich.Paper.IntervalPermutations

/-! # Polynomial-time positions of interval events

The initial permutation numbers all events by their assigned values. The writer can
enumerate those values, compute their scan keys, and count which ones precede a threshold.
-/

noncomputable section

namespace Sandwich

open Complexity Encodings LinearProgramming Permanents IntervalEndpoints
open scoped BigOperators Classical

/-- The scan key of the event specified by its zero-based initial value. -/
def intervalEventKey (code : List Bool) (value : ℕ) : ℕ :=
  let k := matrixOrder code
  let i := value / 2
  if i < k then
    if value % 2 = 0 then (4 * matrixRowFirst code i) * k + i
    else (4 * matrixRowLast code i + 2) * k + i
  else
    if value % 2 = 0 then (4 * (i - k) + 1) * k
    else (4 * (i - k) + 3) * k

/-- The scan key of an encoded event is computed in unary in polynomial time. -/
theorem intervalEventKey_unary {Z : List Bool → List Bool} {V : List Bool → ℕ}
    (hZ : Z ∈ FP) (hV : UnaryFn V) : UnaryFn (fun z => intervalEventKey (Z z) (V z)) := by
  have hk := matrixOrder_unary.comp hZ
  have hi := hV.div (UnaryFn.const 2)
  have hrow := FPPred.lt hi hk
  have heven := FPPred.eq (hV.mod (UnaryFn.const 2)) (UnaryFn.const 0)
  have hs := (UnaryFn.const 4).mul (matrixRowFirst_unary hZ hi)
  have he := (UnaryFn.const 4).mul (matrixRowLast_unary hZ hi)
  have hd := (UnaryFn.const 4).mul (hi.sub hk)
  exact UnaryFn.ite hrow
    (UnaryFn.ite heven ((hs.mul hk).add hi)
      (((he.add (UnaryFn.const 2)).mul hk).add hi))
    (UnaryFn.ite heven ((hd.add (UnaryFn.const 1)).mul hk) ((hd.add (UnaryFn.const 3)).mul hk))

/-- An event's encoded key is the corresponding typed key in the sorted scan. -/
theorem intervalEventKey_eq_eventKey (code : List Bool)
    (hnonempty : ∀ i, ∃ j, matrixEntries code (matrixOrder code) i j = true)
    (event : Event (matrixOrder code)) :
    intervalEventKey code (eventValue event).val =
      (intervalEndpoints (matrixEntries code (matrixOrder code)) hnonempty).eventKey event := by
  rcases event with ⟨i, b⟩ | ⟨i, b⟩
  · have hi := i.isLt
    have hfirst := matrixRowFirst_eq_intervalFirst code hnonempty i
    have hlast := matrixRowLast_eq_intervalLast code hnonempty i
    cases b
    · simp only [intervalEventKey, eventValue, eventKey,
        show 2 * i.val / 2 = i.val by omega, show 2 * i.val % 2 = 0 by omega,
        hi, ite_true, hfirst]
    · simp only [intervalEventKey, eventValue, eventKey,
        show (2 * i.val + 1) / 2 = i.val by omega, show (2 * i.val + 1) % 2 ≠ 0 by omega,
        hi, ite_true, ite_false, hlast]
  · have htest : ¬ matrixOrder code + i.val < matrixOrder code := by omega
    have hsub : matrixOrder code + i.val - matrixOrder code = i.val := by omega
    cases b
    · have hdiv : (2 * matrixOrder code + 2 * i.val) / 2 = matrixOrder code + i.val := by omega
      have heven : (2 * matrixOrder code + 2 * i.val) % 2 = 0 := by omega
      simp only [intervalEventKey, eventValue, eventKey, hdiv, heven, htest, hsub,
        ite_true, ite_false]
    · have hdiv : (2 * matrixOrder code + 2 * i.val + 1) / 2 = matrixOrder code + i.val := by
        omega
      have hodd : (2 * matrixOrder code + 2 * i.val + 1) % 2 ≠ 0 := by omega
      simp only [intervalEventKey, eventValue, eventKey, hdiv, hodd, htest, hsub, ite_false]

/-- Count all the scan events whose key lies below the threshold. -/
def intervalPrefixCount (code : List Bool) (threshold : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (4 * matrixOrder code), if intervalEventKey code j < threshold then 1 else 0

/-- Computing a prefix count for a unary threshold is polynomial-time. -/
theorem intervalPrefixCount_unary {Z : List Bool → List Bool} {T : List Bool → ℕ}
    (hZ : Z ∈ FP) (hT : UnaryFn T) : UnaryFn (fun z => intervalPrefixCount (Z z) (T z)) := by
  have hn := (UnaryFn.const 4).mul (matrixOrder_unary.comp hZ)
  have hkey := intervalEventKey_unary (mem_FP_comp pairFst_mem_FP hZ) UnaryFn.index
  have hcount := hn.count (FPPred.lt hkey (hT.comp pairFst_mem_FP))
  refine hcount.of_eq fun z => ?_
  rw [intervalPrefixCount, Finset.sum_boole]
  simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate, Nat.cast_id]

/-- The coded prefix count equals the number of typed events in the prefix. -/
theorem intervalPrefixCount_eq_eventsBefore (code : List Bool)
    (hnonempty : ∀ i, ∃ j, matrixEntries code (matrixOrder code) i j = true) (threshold : ℕ) :
    intervalPrefixCount code threshold = ((intervalEndpoints
      (matrixEntries code (matrixOrder code)) hnonempty).eventsBefore threshold).card := by
  let k := matrixOrder code
  let ends := intervalEndpoints (matrixEntries code k) hnonempty
  let term := fun j : ℕ => if intervalEventKey code j < threshold then (1 : ℕ) else 0
  change (∑ j ∈ Finset.range (4 * k), term j) = (ends.eventsBefore threshold).card
  rw [← Fin.sum_univ_eq_sum_range term (4 * k),
    ← Equiv.sum_comp (eventValues k) (fun i => term i.val)]
  have hterm (event : Event k) :
      term ((eventValues k event).val) = if ends.eventKey event < threshold then 1 else 0 := by
    change (if intervalEventKey code (eventValue event).val < threshold then 1 else 0) = _
    rw [intervalEventKey_eq_eventKey code hnonempty]
  simp only [hterm, Finset.sum_boole, Nat.cast_id, eventsBefore]

/-- The encoded event's position is its scan prefix count. -/
def intervalEventPosition (code : List Bool) (value : ℕ) : ℕ :=
  intervalPrefixCount code (intervalEventKey code value)

/-- Event positions are polynomial-time in the encoded matrix and the initial value. -/
theorem intervalEventPosition_unary {Z : List Bool → List Bool} {V : List Bool → ℕ}
    (hZ : Z ∈ FP) (hV : UnaryFn V) :
    UnaryFn (fun z => intervalEventPosition (Z z) (V z)) :=
  intervalPrefixCount_unary hZ (intervalEventKey_unary hZ hV)

/-- The encoded and typed scan positions coincide on every event. -/
theorem intervalEventPosition_eq_eventPosition (code : List Bool)
    (hnonempty : ∀ i, ∃ j, matrixEntries code (matrixOrder code) i j = true)
    (event : Event (matrixOrder code)) :
    intervalEventPosition code (eventValue event).val =
      ((intervalEndpoints (matrixEntries code (matrixOrder code)) hnonempty).eventPosition
        event).val := by
  rw [intervalEventPosition, intervalEventKey_eq_eventKey code hnonempty,
    intervalPrefixCount_eq_eventsBefore code hnonempty]
  rfl

end Sandwich
