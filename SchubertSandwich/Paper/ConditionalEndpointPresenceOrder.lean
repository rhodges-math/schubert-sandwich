import SchubertSandwich.Paper.ConditionalEndpointOutputOrder
import Mathlib.Data.List.OfFn

/-! # The bounded scan visits the padded output in the order used by elimination -/

namespace Sandwich

/-- Scan consecutive slots while counting only those whose tags are present. -/
def selectPresentSlot {α : Type*} (tag : ℕ → Option α) : ℕ → ℕ → ℕ → Option α
  | 0, _, _ => none
  | fuel + 1, cursor, ordinal =>
    match tag cursor with
    | none => selectPresentSlot tag fuel (cursor + 1) ordinal
    | some found => match ordinal with
      | 0 => some found
      | ordinal + 1 => selectPresentSlot tag fuel (cursor + 1) ordinal

private theorem selectPresentSlot_eq {α : Type*} (tag : ℕ → Option α)
    (fuel cursor ordinal : ℕ) :
    selectPresentSlot tag fuel cursor ordinal =
      ((List.ofFn (fun i : Fin fuel => tag (cursor + i.val))).filterMap id)[ordinal]? := by
  induction fuel generalizing cursor ordinal with
  | zero => simp [selectPresentSlot]
  | succ fuel ih =>
    have next : (fun i : Fin fuel => tag (cursor + i.succ.val)) =
        (fun i : Fin fuel => tag (cursor + 1 + i.val)) := by
      funext i
      congr 1
      simp only [Fin.val_succ]
      omega
    simp only [List.ofFn_succ, Fin.val_zero, Nat.add_zero, next, selectPresentSlot]
    cases ht : tag cursor with
    | none => simpa only [List.filterMap_cons, id_eq, ht] using ih (cursor + 1) ordinal
    | some found =>
      cases ordinal with
      | zero => rfl
      | succ ordinal =>
        simpa only [List.filterMap_cons, id_eq, ht, List.getElem?_cons_succ]
          using ih (cursor + 1) ordinal

/-- One padded slot is numbered in row-major order. -/
def endpointPresenceTag (factor width : ℕ) (read : ℕ → Bool) (cursor : ℕ) :
    Option (Fin factor × Fin factor) :=
  if h : cursor < factor * factor then
    have positive : 0 < factor := by by_contra hf; simp [Nat.eq_zero_of_not_pos hf] at h
    let row : Fin factor := ⟨cursor / factor, (Nat.div_lt_iff_lt_mul positive).2 h⟩
    let column : Fin factor := ⟨cursor % factor, Nat.mod_lt _ positive⟩
    if read (endpointAtomPresenceAddress factor width row.val column.val) then some (row, column)
    else none
  else none

private theorem endpointPresenceTag_rowColumn {factor width : ℕ} (read : ℕ → Bool)
    (row column : Fin factor) :
    endpointPresenceTag factor width read (row.val * factor + column.val) =
      if read (endpointAtomPresenceAddress factor width row.val column.val) then some (row, column)
      else none := by
  have positive : 0 < factor := Nat.zero_lt_of_lt column.isLt
  have fit : row.val * factor + column.val < factor * factor := by
    calc
      _ < row.val * factor + factor := Nat.add_lt_add_left column.isLt _
      _ = row.val.succ * factor := by rw [Nat.succ_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt row.isLt)
  have left : (row.val * factor + column.val) / factor = row.val := by
    rw [Nat.mul_comm row.val, Nat.mul_add_div positive, Nat.div_eq_of_lt column.isLt, Nat.add_zero]
  have right : (row.val * factor + column.val) % factor = column.val := by
    rw [Nat.mul_comm row.val, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt column.isLt]
  simp only [endpointPresenceTag, dite_eq_left fit, left, right]

/-- The linear cursor selects exactly the slot returned by the unpadded polynomial order. -/
theorem endpointPresenceScan_eq (factor width ordinal : ℕ) (read : ℕ → Bool) :
    selectPresentSlot (endpointPresenceTag factor width read) (factor * factor) 0 ordinal =
      endpointOutputLocation factor width read ordinal := by
  rw [selectPresentSlot_eq]
  simp only [Nat.zero_add]
  rw [List.ofFn_mul, List.filterMap_flatten, List.map_ofFn]
  unfold endpointOutputLocation
  apply congrArg (fun xs : List (List (Fin factor × Fin factor)) => xs.flatten[ordinal]?)
  apply congrArg List.ofFn
  funext row
  simp only [Function.comp_apply, List.ofFn_eq_map, List.filterMap_map,
    endpointPresenceTag_rowColumn, id_eq]

end Sandwich
