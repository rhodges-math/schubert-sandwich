import SchubertSandwich.Paper.ConditionalTableProgram
import SchubertSandwich.Paper.ConditionalTableDescriptionProof
import SchubertSandwich.Paper.ConditionalDecoder.RootParameterBounds
import SchubertSandwich.Paper.ConditionalDecoder.TargetAdviceLength

/-! # Polynomial description and recursion-frame lengths for TableBit -/

namespace Sandwich

open Complexity Encodings RelativizedClasses

local notation "d[" n "]" => (2 * (n * n))

private theorem tableIndexCode_size_le (value : ℕ) : value.size ≤ (tableIndexCode value).length :=
  by
  by_cases h : value = 0
  · simp [h, tableIndexCode]
  · rw [tableIndexCode, ite_eq_right h, length_positiveIntCode]
    rw [Nat.size_eq_bits_len]
    omega

/-- Every record consumes at least one bit of the untagged stream. -/
theorem tableEntries_count_le (entries : List TargetAdvanceRecord) :
    entries.length ≤ (entries.flatMap TargetAdvanceRecord.tableCode).length := by
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
    have h : 1 ≤ entry.tableCode.length := by
      cases entry with
      | bit _ => rfl
      | endpoint p q =>
        by_cases hp : p = 0
        · simp [TargetAdvanceRecord.tableCode, tableIndexCode, hp]
        · simp only [TargetAdvanceRecord.tableCode, tableIndexCode, ite_eq_right hp,
            List.length_append, length_positiveIntCode]
          omega
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    omega

/-- The table's description size bounds the two endpoint indices of every stored record. -/
theorem tableEndpointIndices_size_le {entries : List TargetAdvanceRecord} {polynomial root : ℕ}
    (h : TargetAdvanceRecord.endpoint polynomial root ∈ entries) :
    polynomial.size + root.size ≤ (entries.flatMap TargetAdvanceRecord.tableCode).length := by
  have whole : (TargetAdvanceRecord.endpoint polynomial root).tableCode.length ≤
      (entries.flatMap TargetAdvanceRecord.tableCode).length := by
    induction entries with
    | nil => cases h
    | cons entry rest ih =>
      simp only [List.flatMap_cons, List.length_append]
      rcases List.mem_cons.mp h with eq | tail
      · rw [← eq]
        exact Nat.le_add_right _ _
      · exact (ih tail).trans (Nat.le_add_left _ _)
  simp only [TargetAdvanceRecord.tableCode, List.length_append] at whole
  exact (Nat.add_le_add (tableIndexCode_size_le _) (tableIndexCode_size_le _)).trans whole

/-- Both arc indices and the selected rounded digit can be encoded using the same short readout. -/
theorem encodeTableBit_lengths {n ell : ℕ} (desc : List Bool) (r : Fin (2 ^ ell)) :
    (encodeTableBit n desc r).length = 2 * n + 2 * desc.length + ell + 4 := by
  simp only [encodeTableBit, pair_length, unaryList, List.length_replicate, List.length_ofFn]
  omega

/-- The complete fixed description is a polynomial in rank and the binary table length. -/
theorem tableDescription_bound_power {n ell : ℕ} (hn : 2 ≤ n) (he : 0 < ell)
    (count power : ℕ) :
    let N := n + ell
    let L := 2 ^ ell
    2 * (L.size + 3 * n * Nat.clog 2 (n + 1) + n * (n + 1) + d[n].size + 2 +
      d[n] * targetBinWidth d[n] L) + (4 * N ^ power + 6) *
      (count * d[n] ^ 3 * Nat.clog 2 (L + 2)) + 8 ≤ N ^ (max 4 (power + 7) + (160 * count + 100))
        := by
  intro N L
  have hnN : 2 ≤ N := by dsimp [N]; omega
  have pos : 0 < N := by omega
  have nle : n ≤ N := Nat.le_add_right _ _
  have ele : ell ≤ N := Nat.le_add_left _ _
  have N2 : N ≤ N ^ 2 := by rw [pow_two]; nlinarith
  have N4 : N ^ 2 ≤ N ^ 4 := Nat.pow_le_pow_right pos (by decide)
  have dBound : d[n] ≤ 2 * N ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul nle nle)
  have perm : 3 * n * Nat.clog 2 (n + 1) ≤ 3 * N ^ 2 := by
    rw [Nat.mul_assoc, pow_two]
    apply Nat.mul_le_mul_left _ (Nat.mul_le_mul nle ?_)
    exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2
      ((show n + 1 ≤ N by dsimp [N]; omega).trans Nat.lt_two_pow_self.le)
  have chart : n * (n + 1) ≤ N ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul nle (by dsimp [N]; omega)
  have bins : d[n] * targetBinWidth d[n] L ≤ 24 * N ^ 4 := by
    have len := targetBinWidth_size_le d[n] ell
    have width : targetBinWidth d[n] L ≤ 12 * N ^ 2 := by
      change targetBinWidth d[n] L ≤ _ at len
      omega
    exact (Nat.mul_le_mul dBound width).trans_eq (by ring)
  have clog : Nat.clog 2 (L + 2) ≤ 2 * N := by
    have lpos : 2 ≤ L := Nat.pow_le_pow_right Nat.zero_lt_two he
    have h : L + 2 ≤ (2 : ℕ) ^ (ell + 1) := by rw [pow_succ]; omega
    exact ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 h).trans (by omega)
  have middle : count * d[n] ^ 3 * Nat.clog 2 (L + 2) ≤ 16 * count * N ^ 7 := by
    have cube := Nat.pow_le_pow_left dBound 3
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left count cube) clog).trans_eq (by ring)
  have fixed : 2 * (L.size + 3 * n * Nat.clog 2 (n + 1) + n * (n + 1) + d[n].size + 2 +
      d[n] * targetBinWidth d[n] L) + 8 ≤ 100 * N ^ 4 := by
    have dSize := Nat.size_le.mpr (Nat.lt_two_pow_self (n := d[n]))
    have lSize : L.size = ell + 1 := Nat.size_pow
    omega
  let e := max 4 (power + 7)
  have one := Nat.one_le_pow power N pos
  have flex : (4 * N ^ power + 6) * (count * d[n] ^ 3 * Nat.clog 2 (L + 2)) ≤
      (160 * count) * N ^ (power + 7) := by
    calc
      _ ≤ (10 * N ^ power) * (16 * count * N ^ 7) := Nat.mul_le_mul (by omega) middle
      _ = _ := by rw [pow_add]; ring
  calc
    _ ≤ 100 * N ^ 4 + (160 * count) * N ^ (power + 7) := by omega
    _ ≤ 100 * N ^ e + (160 * count) * N ^ e := by
      exact Nat.add_le_add
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (le_max_left _ _)))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (le_max_right _ _)))
    _ = (160 * count + 100) * N ^ e := by ring
    _ ≤ _ := by
      rw [pow_add]
      change _ ≤ N ^ e * N ^ (160 * count + 100)
      rw [Nat.mul_comm (N ^ e)]
      exact Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hnN _))

end Sandwich
