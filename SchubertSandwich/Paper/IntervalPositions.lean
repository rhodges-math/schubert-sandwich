import SchubertSandwich.Paper.IntervalEndpoints
import Mathlib.Data.Fintype.EquivFin

/-! # Positions and cuts for interval rows

Every row contributes an opening and a closing endpoint. Every column contributes
one dummy position after the openings and another after the closings. A finite
prefix count gives the position of each event in the column scan.
-/

noncomputable section

namespace Sandwich.IntervalEndpoints

open scoped Classical

/-- Events consist of the two endpoints for each row and the two dummies for each column.
Within either pair, false denotes the earlier event. -/
abbrev Event (k : ℕ) := (Fin k × Bool) ⊕ (Fin k × Bool)

private theorem card_event (k : ℕ) : Fintype.card (Event k) = 4 * k := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  omega

/-- The opening event of a row. -/
def opening {k : ℕ} (row : Fin k) : Event k := .inl (row, false)

/-- The closing event of a row. -/
def closing {k : ℕ} (row : Fin k) : Event k := .inl (row, true)

/-- The dummy ending the opening block in this column. -/
def cutDummy {k : ℕ} (column : Fin k) : Event k := .inr (column, false)

/-- The dummy following all closings in this column. -/
def afterDummy {k : ℕ} (column : Fin k) : Event k := .inr (column, true)

/-- The unary key orders events by column, position within the column, and row. -/
def eventKey {k : ℕ} (ends : IntervalEndpoints k) : Event k → ℕ
  | .inl (row, false) => (4 * (ends.first row).val) * k + row.val
  | .inl (row, true) => (4 * (ends.last row).val + 2) * k + row.val
  | .inr (column, false) => (4 * column.val + 1) * k
  | .inr (column, true) => (4 * column.val + 3) * k

private theorem block_lt {k a b i j : ℕ} (h : a < b) (hi : i < k) :
    a * k + i < b * k + j := by
  have hmul := Nat.mul_le_mul_right k (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at hmul
  omega

private theorem block_eq {k a b i j : ℕ} (hi : i < k) (hj : j < k)
    (h : a * k + i = b * k + j) : a = b ∧ i = j := by
  have hab : a = b := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hab | hba
    · exact (block_lt (j := j) hab hi).ne h
    · exact (block_lt (j := i) hba hj).ne h.symm
  exact ⟨hab, by subst b; omega⟩

private theorem eventKey_injective {k : ℕ} (ends : IntervalEndpoints k) :
    Function.Injective ends.eventKey := by
  rintro (⟨i, a⟩ | ⟨i, a⟩) (⟨j, b⟩ | ⟨j, b⟩) h <;>
    cases a <;> cases b <;> simp only [eventKey] at h
  all_goals
    have hi := i.isLt
    have hj := j.isLt
    have hk : 0 < k := by omega
    first
    | have h := block_eq hi hj h
      have hij : i = j := Fin.ext h.2
      subst j
      rfl
    | have h := block_eq hk hk (by simpa only [Nat.add_zero] using h)
      have hij : i = j := Fin.ext (by omega)
      subst j
      rfl
    | have h := block_eq hi hj h
      omega
    | have h := block_eq hi hk (by simpa only [Nat.add_zero] using h)
      omega
    | have h := block_eq hk hj (by simpa only [Nat.add_zero] using h)
      omega
    | have h := block_eq hk hk (by simpa only [Nat.add_zero] using h)
      omega

/-- Events whose key precedes the indicated threshold. -/
def eventsBefore {k : ℕ} (ends : IntervalEndpoints k) (threshold : ℕ) : Finset (Event k) :=
  Finset.univ.filter fun event => ends.eventKey event < threshold

private theorem mem_eventsBefore {k : ℕ} (ends : IntervalEndpoints k) (threshold : ℕ)
    (event : Event k) : event ∈ ends.eventsBefore threshold ↔ ends.eventKey event < threshold := by
  simp only [eventsBefore, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem eventsBefore_mono {k : ℕ} (ends : IntervalEndpoints k) :
    Monotone ends.eventsBefore := by
  intro a b hab event hm
  exact (mem_eventsBefore ends b event).mpr
    (lt_of_lt_of_le ((mem_eventsBefore ends a event).mp hm) hab)

private theorem before_card_lt_of_key_lt {k : ℕ} (ends : IntervalEndpoints k)
    (event : Event k) {threshold : ℕ} (h : ends.eventKey event < threshold) :
    (ends.eventsBefore (ends.eventKey event)).card < (ends.eventsBefore threshold).card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_exists_subset_erase.mpr
  refine ⟨event, (mem_eventsBefore ends threshold event).mpr h, ?_⟩
  intro x hx
  have hxkey := (mem_eventsBefore ends _ x).mp hx
  exact Finset.mem_erase.mpr
    ⟨fun heq => hxkey.ne (congrArg ends.eventKey heq), ends.eventsBefore_mono h.le hx⟩

private theorem event_position_lt {k : ℕ} (ends : IntervalEndpoints k) (event : Event k) :
    (ends.eventsBefore (ends.eventKey event)).card < 4 * k := by
  rw [← card_event k, ← Finset.card_univ]
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_exists_subset_erase.mpr
  refine ⟨event, Finset.mem_univ _, ?_⟩
  intro x hx
  exact Finset.mem_erase.mpr ⟨fun heq =>
    ((mem_eventsBefore ends _ x).mp hx).ne (congrArg ends.eventKey heq), Finset.mem_univ _⟩

/-- Position of an event in the sorted sequence of all 4k events. -/
def eventPosition {k : ℕ} (ends : IntervalEndpoints k) (event : Event k) : Fin (4 * k) :=
  ⟨(ends.eventsBefore (ends.eventKey event)).card, event_position_lt ends event⟩

/-- Position order is exactly key order. -/
theorem eventPosition_lt_iff {k : ℕ} (ends : IntervalEndpoints k) (x y : Event k) :
    ends.eventPosition x < ends.eventPosition y ↔ ends.eventKey x < ends.eventKey y := by
  constructor
  · intro h
    by_contra hh
    exact h.not_ge (Finset.card_le_card (ends.eventsBefore_mono (Nat.le_of_not_lt hh)))
  · exact before_card_lt_of_key_lt ends x

/-- Position provides a bijective numbering of the events. -/
def eventNumbering {k : ℕ} (ends : IntervalEndpoints k) : Event k ≃ Fin (4 * k) :=
  Equiv.ofBijective ends.eventPosition
    ((Fintype.bijective_iff_injective_and_card ends.eventPosition).mpr
      ⟨fun x y h => ends.eventKey_injective (by
        apply le_antisymm
        · exact le_of_not_gt (fun hh => ((ends.eventPosition_lt_iff y x).mpr hh).ne h.symm)
        · exact le_of_not_gt (fun hh => ((ends.eventPosition_lt_iff x y).mpr hh).ne h)),
        by rw [card_event, Fintype.card_fin]⟩)

/-- The cut separates the openings and closings in this column. -/
def cutPrefix {k : ℕ} (ends : IntervalEndpoints k) (column : Fin k) : ℕ :=
  (ends.eventsBefore ((4 * column.val + 2) * k)).card

/-- An event lies before the cut boundary precisely when its key is in that prefix. -/
theorem eventPosition_lt_cutPrefix {k : ℕ} (ends : IntervalEndpoints k) (event : Event k)
    (column : Fin k) :
    (ends.eventPosition event).val < ends.cutPrefix column ↔
      ends.eventKey event < (4 * column.val + 2) * k := by
  constructor
  · intro h
    by_contra hh
    exact h.not_ge (Finset.card_le_card (ends.eventsBefore_mono (Nat.le_of_not_lt hh)))
  · exact before_card_lt_of_key_lt ends event


private theorem cutDummy_lt_prefix {k : ℕ} (ends : IntervalEndpoints k) (column : Fin k) :
    (ends.eventPosition (cutDummy column)).val < ends.cutPrefix column := by
  apply (ends.eventPosition_lt_cutPrefix _ _).mpr
  simp only [cutDummy, eventKey]
  have hk := column.isLt
  have h := block_lt (k := k) (i := 0) (j := 0)
    (show 4 * column.val + 1 < 4 * column.val + 2 by omega) (by omega)
  simpa only [Nat.add_zero] using h

private theorem prefix_le_afterDummy {k : ℕ} (ends : IntervalEndpoints k) (column : Fin k) :
    ends.cutPrefix column ≤ (ends.eventPosition (afterDummy column)).val := by
  apply Finset.card_le_card (ends.eventsBefore_mono _)
  change (4 * column.val + 2) * k ≤ (4 * column.val + 3) * k
  exact Nat.mul_le_mul_right _ (by omega)

private theorem cutPrefix_pos {k : ℕ} (ends : IntervalEndpoints k) (column : Fin k) :
    0 < ends.cutPrefix column :=
  Nat.zero_lt_of_lt (ends.cutDummy_lt_prefix column)

/-- A cut is indexed by the last position before the closing phase of its column. -/
def cut {k : ℕ} (ends : IntervalEndpoints k) (column : Fin k) : Fin (4 * k - 1) :=
  ⟨ends.cutPrefix column - 1, by
    have h := ends.prefix_le_afterDummy column
    have hpos := ends.cutPrefix_pos column
    have hlast := (ends.eventPosition (afterDummy column)).isLt
    omega⟩

/-- The two dummy positions make the simple reflections at the cuts nonadjacent. -/
theorem cut_separated {k : ℕ} (ends : IntervalEndpoints k) {i j : Fin k} (hij : i < j) :
    (ends.cut i).val + 1 < (ends.cut j).val := by
  have h := ends.prefix_le_afterDummy i
  have h' := ends.cutDummy_lt_prefix j
  have hmid : ends.eventPosition (afterDummy i) < ends.eventPosition (cutDummy j) := by
    apply (ends.eventPosition_lt_iff _ _).mpr
    have hi := i.isLt
    have hij' : i.val < j.val := hij
    have hkey := block_lt (k := k) (i := 0) (j := 0)
      (show 4 * i.val + 3 < 4 * j.val + 1 by omega) (by omega)
    simpa only [eventKey, afterDummy, cutDummy, Nat.add_zero] using hkey
  have hip := ends.cutPrefix_pos i
  have hmid' : (ends.eventPosition (afterDummy i)).val <
      (ends.eventPosition (cutDummy j)).val := hmid
  change ends.cutPrefix i - 1 + 1 < ends.cutPrefix j - 1
  omega

private theorem opening_before_iff {k : ℕ} (ends : IntervalEndpoints k) (row column : Fin k) :
    ends.eventKey (opening row) < (4 * column.val + 2) * k ↔ ends.first row ≤ column := by
  change (4 * (ends.first row).val) * k + row.val < (4 * column.val + 2) * k ↔
    (ends.first row).val ≤ column.val
  have hr := row.isLt
  constructor
  · intro h
    by_contra hn
    have hb := block_lt (k := k) (i := 0) (j := row.val)
      (show 4 * column.val + 2 < 4 * (ends.first row).val by omega) (by omega)
    rw [Nat.add_zero] at hb
    omega
  · intro h
    have hb := block_lt (k := k) (i := row.val) (j := 0)
      (show 4 * (ends.first row).val < 4 * column.val + 2 by omega) hr
    rwa [Nat.add_zero] at hb

private theorem closing_before_iff {k : ℕ} (ends : IntervalEndpoints k) (row column : Fin k) :
    ends.eventKey (closing row) < (4 * column.val + 2) * k ↔ ends.last row < column := by
  change (4 * (ends.last row).val + 2) * k + row.val < (4 * column.val + 2) * k ↔
    (ends.last row).val < column.val
  have hr := row.isLt
  constructor
  · intro h
    by_contra hn
    have hm := Nat.mul_le_mul_right k (show 4 * column.val + 2 ≤
      4 * (ends.last row).val + 2 by omega)
    omega
  · intro h
    have hb := block_lt (k := k) (i := row.val) (j := 0)
      (show 4 * (ends.last row).val + 2 < 4 * column.val + 2 by omega) hr
    rwa [Nat.add_zero] at hb

/-- The opening precedes the closing of its own row. -/
theorem opening_position_lt_closing {k : ℕ} (ends : IntervalEndpoints k) (row : Fin k) :
    ends.eventPosition (opening row) < ends.eventPosition (closing row) := by
  apply (ends.eventPosition_lt_iff _ _).mpr
  rw [opening, closing, eventKey, eventKey]
  have h : (ends.first row).val ≤ (ends.last row).val := ends.first_le_last row
  exact block_lt (by omega) row.isLt

/-- A row's two endpoints cross a cut exactly at the allowed columns of that row. -/
theorem endpoints_cross_cut_iff {k : ℕ} (ends : IntervalEndpoints k) (row column : Fin k) :
    (ends.eventPosition (opening row)).val ≤ (ends.cut column).val ∧
        (ends.cut column).val < (ends.eventPosition (closing row)).val ↔
      ends.first row ≤ column ∧ column ≤ ends.last row := by
  have hpos := ends.cutPrefix_pos column
  have hopen := (ends.eventPosition_lt_cutPrefix (opening row) column).trans
    (ends.opening_before_iff row column)
  have hclose := (ends.eventPosition_lt_cutPrefix (closing row) column).trans
    (ends.closing_before_iff row column)
  change (ends.eventPosition (opening row)).val ≤ ends.cutPrefix column - 1 ∧
        ends.cutPrefix column - 1 < (ends.eventPosition (closing row)).val ↔ _
  constructor
  · rintro ⟨hp, hq⟩
    refine ⟨hopen.mp (by omega), le_of_not_gt (fun h => ?_)⟩
    have := hclose.mpr h
    omega
  · rintro ⟨hp, hq⟩
    have hleft := hopen.mpr hp
    have hright := not_lt.mpr hq
    have hlate : ¬ (ends.eventPosition (closing row)).val < ends.cutPrefix column :=
      fun h => hright (hclose.mp h)
    omega

end Sandwich.IntervalEndpoints
