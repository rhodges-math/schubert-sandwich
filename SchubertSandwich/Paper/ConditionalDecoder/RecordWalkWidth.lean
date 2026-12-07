import SchubertSandwich.Paper.ConditionalDecoder.RecordWalkCorrect

/-! # A compact width that covers all score keys and record positions -/

namespace Sandwich

open Complexity RelativizedClasses

/-- Lengths of the compact fields bound the size of every score key. -/
def targetRecordWalkWidth (d L records : ℕ) : ℕ :=
  (L + 2).size + 2 * d.size + records.size + 4

/-- The workspace width applies to starts, record indices, and their lexicographic score keys. -/
theorem targetRecordWalkWidth_spec {d L records : ℕ} {s j : ℕ}
    (hs : s ≤ L + 1) (hj : j ≤ records) (m : Fin d → ℕ)
    (hm : ∀ i, m i ≤ targetRadiusExponent d L) :
    s < 2 ^ targetRecordWalkWidth d L records ∧ j < 2 ^ targetRecordWalkWidth d L records ∧
      ∀ i : Fin d, d * targetScore m s i + i.val < 2 ^ targetRecordWalkWidth d L records := by
  let width := targetRecordWalkWidth d L records
  have hstart : (L + 2).size ≤ width := by unfold width targetRecordWalkWidth; omega
  have hrecord : records.size ≤ width := by unfold width targetRecordWalkWidth; omega
  refine ⟨(lt_of_le_of_lt (hs.trans (by omega)) (Nat.lt_size_self (L + 2))).trans_le
    (Nat.pow_le_pow_right (by decide) hstart),
    (hj.trans_lt (Nat.lt_size_self records)).trans_le (Nat.pow_le_pow_right (by decide) hrecord),
      ?_⟩
  intro i
  have hd : 0 < d := Nat.zero_lt_of_lt i.isLt
  have hJ : targetCoordinateNumber i ≤ d := Nat.succ_le_of_lt i.isLt
  have hxs := Nat.mul_le_mul hJ (hs.trans (by omega : L + 1 ≤ L + 2))
  have hms : m i ≤ 4 * d * (L + 2) := hm i
  have hscore : targetScore m s i ≤ 5 * d * (L + 2) := by
    unfold targetScore
    have h := Nat.add_le_add hms hxs
    convert h using 1
    ring
  have hsmall : d ≤ d ^ 2 * (L + 2) := by
    calc
      d = d * 1 := (Nat.mul_one _).symm
      _ ≤ d * (d * (L + 2)) :=
        Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr
          (Nat.mul_ne_zero hd.ne' (by omega)))
      _ = _ := by ring
  have hval : d * targetScore m s i + i.val ≤ 6 * d ^ 2 * (L + 2) := by
    calc
      _ ≤ d * (5 * d * (L + 2)) + d := Nat.add_le_add (Nat.mul_le_mul_left _ hscore) i.isLt.le
      _ ≤ d * (5 * d * (L + 2)) + d ^ 2 * (L + 2) := Nat.add_le_add_left hsmall _
      _ = _ := by ring
  have hpow : (L + 2).size + 2 * d.size + 3 ≤ width := by
    unfold width targetRecordWalkWidth
    omega
  have hD : d ^ 2 < (2 ^ d.size) ^ 2 := by
    simpa only [pow_two] using Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self d) (Nat.lt_size_self d)
  refine hval.trans_lt ((?_ : 6 * d ^ 2 * (L + 2) < 2 ^ ((L + 2).size + 2 * d.size + 3)).trans_le
    (Nat.pow_le_pow_right (by decide) hpow))
  calc
    _ < 8 * (2 ^ d.size) ^ 2 * 2 ^ (L + 2).size :=
      Nat.mul_lt_mul_of_lt_of_lt
        (Nat.mul_lt_mul_of_lt_of_lt (by decide : 6 < 8) hD) (Nat.lt_size_self (L + 2))
    _ = _ := by rw [pow_add, pow_add, Nat.mul_comm 2 d.size, pow_mul]; ring

/-- The scanner width is polynomial-time writable from the binary length and unary counts. -/
theorem targetRecordWalkWidth_unary {D Records : List Bool → ℕ} {L : List Bool → List Bool}
    (hd : UnaryFn D) (hrecords : UnaryFn Records) (hl : L ∈ FP) :
    UnaryFn (fun z => targetRecordWalkWidth (D z) (Nat.fromBitsLE (L z)) (Records z)) := by
  have hLength := UnaryFn.length (binaryAddressAdd_mem_FP hl (constFn_mem_FP (Nat.bits 2)))
  refine (((hLength.add ((UnaryFn.const 2).mul hd.size)).add hrecords.size).add (UnaryFn.const
    4)).of_eq
    fun z => ?_
  simp only [Nat.fromBitsLE_bits, Nat.size_eq_bits_len, targetRecordWalkWidth]

end Sandwich
