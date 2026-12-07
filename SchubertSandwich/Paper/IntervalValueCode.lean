import SchubertSandwich.Paper.IntervalPositionCode

/-! # Polynomial-time initial and target values in the interval triple -/

namespace Sandwich

open Complexity Encodings LinearProgramming Permanents IntervalEndpoints

/-- Read the unique event at a given position by scanning the ordered initial values. -/
def intervalInitialValue (code : List Bool) (position : ℕ) : ℕ :=
  firstIdx (fun value => intervalEventPosition code value = position) (4 * matrixOrder code)

/-- Finding the initial value at a scan position is polynomial-time. -/
theorem intervalInitialValue_unary {Z : List Bool → List Bool} {P : List Bool → ℕ}
    (hZ : Z ∈ FP) (hP : UnaryFn P) : UnaryFn (fun z => intervalInitialValue (Z z) (P z)) := by
  have hposition := intervalEventPosition_unary (mem_FP_comp pairFst_mem_FP hZ) UnaryFn.index
  apply UnaryFn.firstIdx_of_iff ((UnaryFn.const 4).mul (matrixOrder_unary.comp hZ))
    (FPPred.eq hposition (hP.comp pairFst_mem_FP))
  intro x j _
  simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]

/-- The target exchanges the two consecutive values of each row and keeps the dummy values. -/
def intervalTargetValue (code : List Bool) (position : ℕ) : ℕ :=
  let value := intervalInitialValue code position
  if value < 2 * matrixOrder code then
    if value % 2 = 0 then value + 1 else value - 1
  else value

/-- Finding the target value at a scan position is polynomial-time. -/
theorem intervalTargetValue_unary {Z : List Bool → List Bool} {P : List Bool → ℕ}
    (hZ : Z ∈ FP) (hP : UnaryFn P) : UnaryFn (fun z => intervalTargetValue (Z z) (P z)) := by
  have hv := intervalInitialValue_unary hZ hP
  have hn := (UnaryFn.const 2).mul (matrixOrder_unary.comp hZ)
  exact UnaryFn.ite (FPPred.lt hv hn)
    (UnaryFn.ite (FPPred.eq (hv.mod (UnaryFn.const 2)) (UnaryFn.const 0))
      (hv.add (UnaryFn.const 1)) (hv.sub (UnaryFn.const 1))) hv

/-- The positional lookup recovers the initial permutation value. -/
theorem intervalInitialValue_eq_initial (code : List Bool)
    (hnonempty : ∀ i, ∃ j, matrixEntries code (matrixOrder code) i j = true)
    (position : Fin (4 * matrixOrder code)) :
    intervalInitialValue code position.val =
      ((intervalEndpoints (matrixEntries code (matrixOrder code)) hnonempty).initial
        position).val := by
  let n := matrixOrder code
  let ends := intervalEndpoints (matrixEntries code n) hnonempty
  have hfound (j : ℕ) (hj : j < 4 * n) :
      intervalEventPosition code j = position.val ↔ j = (ends.initial position).val := by
    obtain ⟨event, hjevent⟩ := (eventValues n).surjective ⟨j, hj⟩
    have hevent : (eventValue event).val = j := congrArg Fin.val hjevent
    rw [← hevent, intervalEventPosition_eq_eventPosition code hnonempty event]
    change (ends.eventPosition event).val = position.val ↔
      (eventValue event).val = (ends.initial position).val
    rw [← ends.initial_at_event]
    exact ⟨fun h => congrArg Fin.val (congrArg ends.initial (Fin.ext h)),
      fun h => congrArg Fin.val (ends.initial.injective (Fin.ext h))⟩
  let p := fun j => intervalEventPosition code j = position.val
  have hlt : firstIdx p (4 * n) < 4 * n := firstIdx_lt_iff.mpr
    ⟨(ends.initial position).val, (ends.initial position).isLt,
      (hfound _ (ends.initial position).isLt).mpr rfl⟩
  exact (hfound _ hlt).mp (firstIdx_spec hlt)

/-- The target lookup recovers the target's exchanged endpoint values. -/
theorem intervalTargetValue_eq_target (code : List Bool)
    (hnonempty : ∀ i, ∃ j, matrixEntries code (matrixOrder code) i j = true)
    (position : Fin (4 * matrixOrder code)) :
    intervalTargetValue code position.val =
      ((intervalEndpoints (matrixEntries code (matrixOrder code)) hnonempty).target
        position).val := by
  let n := matrixOrder code
  let ends := intervalEndpoints (matrixEntries code n) hnonempty
  obtain ⟨event, rfl⟩ := ends.eventNumbering.surjective position
  change intervalTargetValue code (ends.eventPosition event).val =
    (ends.target (ends.eventPosition event)).val
  have hread := intervalInitialValue_eq_initial code hnonempty (ends.eventPosition event)
  change intervalInitialValue code (ends.eventPosition event).val =
    (ends.initial (ends.eventPosition event)).val at hread
  rw [ends.initial_at_event] at hread
  rw [intervalTargetValue, hread, ends.target_at_event]
  rcases event with ⟨i, b⟩ | ⟨i, b⟩
  · have hi := i.isLt
    cases b
    · have hlt : 2 * i.val < 2 * n := by omega
      have heven : 2 * i.val % 2 = 0 := by omega
      change (if 2 * i.val < 2 * n then if 2 * i.val % 2 = 0 then 2 * i.val + 1
        else 2 * i.val - 1 else 2 * i.val) = 2 * i.val + 1
      rw [ite_eq_left hlt, ite_eq_left heven]
    · have hlt : 2 * i.val + 1 < 2 * n := by omega
      have hodd : (2 * i.val + 1) % 2 ≠ 0 := by omega
      change (if 2 * i.val + 1 < 2 * n then if (2 * i.val + 1) % 2 = 0 then
        2 * i.val + 1 + 1 else 2 * i.val + 1 - 1 else 2 * i.val + 1) = 2 * i.val
      rw [ite_eq_left hlt, ite_eq_right hodd, Nat.add_sub_cancel]
  · cases b
    · change (if 2 * n + 2 * i.val < 2 * n then _ else _) = 2 * n + 2 * i.val
      rw [ite_eq_right (by omega)]
      rfl
    · change (if 2 * n + 2 * i.val + 1 < 2 * n then _ else _) = 2 * n + 2 * i.val + 1
      rw [ite_eq_right (by omega)]
      rfl

end Sandwich
