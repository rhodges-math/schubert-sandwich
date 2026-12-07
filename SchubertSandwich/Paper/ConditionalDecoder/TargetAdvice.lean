import SchubertSandwich.Paper.ConditionalTargetDecoding
import SchubertSandwich.Paper.ConditionalTargetSelection
import SchubertSandwich.Encodings.BitstringLists

/-! # Advice and block selection for the indexed table decoder -/

namespace Sandwich

open Complexity Encodings

/-- Advice is either one given digit or the two indices selecting an approximate endpoint. -/
inductive TargetAdvanceRecord
  | bit (value : Bool)
  | endpoint (polynomial root : ℕ)

/-- Encode the tagged record using the canonical binary fields. -/
def TargetAdvanceRecord.code : TargetAdvanceRecord → List Bool
  | .bit value => [false, value]
  | .endpoint polynomial root => true :: pair polynomial.bits root.bits

/-- A small-gap advance carries its one-bit record. -/
def TargetAdvanceRecord.isBit : TargetAdvanceRecord → Bool
  | .bit _ => true
  | .endpoint _ _ => false

/-- Both indices in an endpoint record fit in the common advice bound. -/
def TargetAdvanceRecord.Fits (width : ℕ) : TargetAdvanceRecord → Prop
  | .bit _ => True
  | .endpoint p r => p < 2 ^ width ∧ r < 2 ^ width

private theorem TargetAdvanceRecord.code_length_le {width : ℕ} {r : TargetAdvanceRecord}
    (h : r.Fits width) : r.code.length ≤ 3 * width + 3 := by
  cases r with
  | bit _ => simp [TargetAdvanceRecord.code]
  | endpoint p r =>
    obtain ⟨hp, hr⟩ := h
    have hp' := Nat.size_le.mpr hp
    have hr' := Nat.size_le.mpr hr
    rw [← Nat.size_eq_bits_len] at hp' hr'
    simp only [TargetAdvanceRecord.code, List.length_cons, pair, List.length_append,
      delimit_length]
    omega

private theorem recordBody_length_le {width : ℕ} {records : List TargetAdvanceRecord}
    (h : ∀ r ∈ records, r.Fits width) :
    (bitstringListBody (records.map TargetAdvanceRecord.code)).length ≤
      (6 * width + 8) * records.length := by
  induction records with
  | nil => simp [bitstringListBody]
  | cons r records ih =>
    have hr := TargetAdvanceRecord.code_length_le (h r (by simp))
    have hh := ih (fun t ht => h t (by simp [ht]))
    simp only [List.map_cons, bitstringListBody, List.flatMap_cons, List.length_append,
      pair, List.append_nil, delimit_length, List.length_cons] at hh ⊢
    rw [Nat.mul_add, Nat.mul_one]
    omega

/-- The record list uses the same order as the starts computed from the normal bins. -/
def TargetRecordSchedule {d : ℕ} (L : ℕ) (m : Fin d → ℕ)
    (records : List TargetAdvanceRecord) : Prop :=
  records.length = (targetStarts L m).length ∧
    ∀ i : Fin records.length,
      (records.get i).isBit =
        decide (targetScoreGap m ((targetStarts L m).getD i.val 0) < 4 * d)

end Sandwich
