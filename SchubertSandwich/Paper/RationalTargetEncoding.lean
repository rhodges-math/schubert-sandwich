import SchubertSandwich.Paper.RationalTargetWire

/-! # Representing a vector of rational coordinates in binary -/

namespace Sandwich

open Complexity Encodings

private def fractionField {d : ℕ} (t : Fin d → ℚ) (j : Fin (3 * d)) : ℕ :=
  let q := t ⟨j.val / 3, by omega⟩
  if j.val % 3 = 0 then q.num.toNat
  else if j.val % 3 = 1 then (-q.num).toNat
  else q.den - 1

private theorem fractionField_lt {d b : ℕ} {t : Fin d → ℚ}
    (hb : ∀ i, (t i).num.natAbs < 2 ^ b ∧ (t i).den ≤ 2 ^ b) (j : Fin (3 * d)) :
    fractionField t j < 2 ^ b := by
  unfold fractionField
  dsimp only
  obtain ⟨hn, hd⟩ := hb ⟨j.val / 3, by omega⟩
  have hp := (t ⟨j.val / 3, by omega⟩).den_pos
  have hs := Int.toNat_add_toNat_neg_eq_natAbs (t ⟨j.val / 3, by omega⟩).num
  split_ifs <;> omega

private def fractionFields {d b : ℕ} (t : Fin d → ℚ)
    (hb : ∀ i, (t i).num.natAbs < 2 ^ b ∧ (t i).den ≤ 2 ^ b) :
    Fin (3 * d) → Fin (2 ^ b) := fun j => ⟨fractionField t j, fractionField_lt hb j⟩

/-- The common field width and the three integer fields for each coordinate. -/
def rationalTargetCode {d b : ℕ} (t : Fin d → ℚ)
    (hb : ∀ i, (t i).num.natAbs < 2 ^ b ∧ (t i).den ≤ 2 ^ b) : List Bool :=
  pair (List.replicate b true) (fixedFieldsBits b (3 * d) (fractionFields t hb))

/-- Padding all binary coordinates to the maximum field width costs only a factor in dimension. -/
theorem rationalTargetCode_length {d b : ℕ} (t : Fin d → ℚ)
    (hb : ∀ i, (t i).num.natAbs < 2 ^ b ∧ (t i).den ≤ 2 ^ b) :
    (rationalTargetCode t hb).length = 2 * b + 2 + 3 * d * b := by
  simp only [rationalTargetCode, pair_length, List.length_replicate, length_fixedFieldsBits]

private theorem rationalTargetCode_field {d b : ℕ} (t : Fin d → ℚ)
    (hb : ∀ i, (t i).num.natAbs < 2 ^ b ∧ (t i).den ≤ 2 ^ b) (j : Fin (3 * d)) :
    fixedFieldValue b (pairSnd (rationalTargetCode t hb)) j.val = fractionField t j := by
  rw [rationalTargetCode, pairSnd_pair, ← fixedFields_val b (3 * d) _ j,
    fixedFields_fixedFieldsBits]
  rfl

/-- Reading the common-denominator representation recovers every input rational. -/
theorem rationalTargetCode_fraction {d b : ℕ} (t : Fin d → ℚ)
    (hb : ∀ i, (t i).num.natAbs < 2 ^ b ∧ (t i).den ≤ 2 ^ b) (i : Fin d) :
    rationalTargetPoint (rationalTargetCommonNum (rationalTargetCode t hb) d)
      (rationalTargetCommonDen (rationalTargetCode t hb) d) i = t i := by
  let bits := rationalTargetCode t hb
  have hw : rationalTargetFieldWidth bits = b := by
    simp only [bits, rationalTargetCode, rationalTargetFieldWidth, pairFst_pair,
      List.length_replicate]
  have hf (k : ℕ) (hk : k < 3) :
      fixedFieldValue b (pairSnd bits) (3 * i.val + k) =
        if k = 0 then (t i).num.toNat
        else if k = 1 then (-(t i).num).toNat else (t i).den - 1 := by
    let j : Fin (3 * d) := ⟨3 * i.val + k, by omega⟩
    have hdv : j.val / 3 = i.val := by dsimp only [j]; omega
    have hmd : j.val % 3 = k := by dsimp only [j]; omega
    rw [rationalTargetCode_field t hb j]
    simp only [fractionField, hmd, show (⟨j.val / 3, by omega⟩ : Fin d) = i from Fin.ext hdv]
  have hm : rationalTargetCoordinateNum bits i.val = (t i).num := by
    change (fixedFieldValue (rationalTargetFieldWidth bits) (pairSnd bits) (3 * i.val) : ℤ) -
      fixedFieldValue (rationalTargetFieldWidth bits) (pairSnd bits) (3 * i.val + 1) = _
    rw [hw, ← Nat.add_zero (3 * i.val), hf 0 (by decide), hf 1 (by decide)]
    simp only [↓reduceIte, Nat.one_ne_zero]
    exact Int.toNat_sub_toNat_neg _
  have hd : rationalTargetCoordinateDen bits i.val = (t i).den := by
    change (fixedFieldValue (rationalTargetFieldWidth bits) (pairSnd bits) (3 * i.val + 2) : ℤ) +
      1 = _
    rw [hw, hf 2 (by decide)]
    have hden := (t i).den_pos
    simp only [show (2 : ℕ) ≠ 0 from by decide, show (2 : ℕ) ≠ 1 from by decide, ↓reduceIte]
    omega
  change (rationalTargetCommonNum bits d i.val : ℚ) / (rationalTargetCommonDen bits d : ℚ) = _
  rw [rationalTargetCommon_fraction bits i.isLt, hm, hd, Int.cast_natCast, Rat.num_div_den]

end Sandwich
