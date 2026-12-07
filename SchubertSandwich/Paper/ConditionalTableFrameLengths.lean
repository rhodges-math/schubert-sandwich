import SchubertSandwich.Paper.ConditionalTableSpace

/-! # Uniform frame lengths for the untagged scan and endpoint simulation -/

namespace Sandwich

open Complexity Encodings RelativizedClasses

local notation "d[" n "]" => (2 * (n * n))

/-- The untagged entry stream fits inside the raw input word. -/
theorem tableMachineStream_length_le {n L ell : ℕ} (u v w : Equiv.Perm (Fin n))
    (chart : TargetChart n) (m : Fin d[n] → Fin (targetRadiusExponent d[n] L + 1))
    (entries : List TargetAdvanceRecord) (r : Fin (2 ^ ell)) :
    (entries.flatMap TargetAdvanceRecord.tableCode).length ≤
      (encodeTableBit n (targetTableDescription ![u, v, w] chart m entries) r).length := by
  rw [encodeTableBit_lengths]
  simp only [targetTableDescription, pair_length]
  omega

/-- The endpoint prefix shares the bounded rank, triple, chart, length and bin fields. -/
theorem tableEndpointPrefix_length_le {n L ell : ℕ} (u v w : Equiv.Perm (Fin n))
    (chart : TargetChart n) (m : Fin d[n] → Fin (targetRadiusExponent d[n] L + 1))
    (entries : List TargetAdvanceRecord) (r : Fin (2 ^ ell)) :
    let input := encodeTableBit n (targetTableDescription ![u, v, w] chart m entries) r
    (tableEndpointPrefix input).length ≤ input.length := by
  dsimp only
  rw [tableEndpointPrefix_fields, encodeTableBit_lengths]
  simp only [pair_length, targetTableDescription, unaryList, List.length_replicate, List.length_nil]
  omega

/-- The local workspace charges a copy of the shared input and one bounded endpoint state. -/
def tableFrameBudget (input : List Bool) (ell spacing endpointSpace : ℕ) : ℕ :=
  200 * (input.length + ell + spacing.size + endpointSpace + 2)

/-- A scan frame holds just the shared description, the current suffix and three compact indices. -/
theorem tableCursorFrame_fits {ell : ℕ} (input stream : List Bool)
    (spacing endpointSpace remaining requested start : ℕ)
    (bound : remaining ≤ input.length + 1)
    (hr : requested ≤ 2 ^ ell) (hs : start ≤ 2 ^ ell) (short : stream.length ≤ input.length) :
    (tableCursorFrame input remaining requested start stream).length ≤
      tableFrameBudget input ell spacing endpointSpace := by
  have r := Nat.size_le_size hr
  have s := Nat.size_le_size hs
  have b : remaining.size ≤ remaining := Nat.size_le.mpr Nat.lt_two_pow_self
  rw [Nat.size_pow] at r s
  unfold tableFrameBudget
  simp only [tableCursorFrame, phasedRecordFrame, tableScanPayload, tableScanContext, pair_length,
    Nat.size_eq_bits_len, List.length_cons]
  omega

/-- The saved subroutine consists of the clipped endpoint request, a short continuation, and the
oracle stack whose bound was established for the requested bit. -/
theorem tableWorkerFrame_fits {n ell : ℕ} (u v w : Equiv.Perm (Fin n))
    (chart : TargetChart n) (m : Fin d[n] → Fin (targetRadiusExponent d[n] (2 ^ ell) + 1))
    (entries : List TargetAdvanceRecord) (r : Fin (2 ^ ell)) (remaining requested start : ℕ)
    (polynomial root spacing endpointSpace : ℕ) (pivot : Fin d[n])
    (mode previous : Bool) (word : List Bool) :
    let input := encodeTableBit n (targetTableDescription ![u, v, w] chart m entries) r
    let header := tableEndpointBase input start polynomial root
    let scale := spacing * (pivot.val + 1) * requested
    let context := tableWorkerContext input header remaining scale mode previous
    remaining ≤ input.length + 1 → requested ≤ 2 ^ ell → start ≤ 2 ^ ell →
    TargetAdvanceRecord.endpoint polynomial root ∈ entries →
    word.length ≤ max 2 endpointSpace →
    (phasedRecordFrame true false remaining (packedOracleWorkerPayload context word)).length ≤
      tableFrameBudget input ell spacing endpointSpace := by
  intro input header scale context bound hr hs hStored fits
  have hs' := Nat.size_le_size hs
  have hr' := Nat.size_le_size hr
  rw [Nat.size_pow] at hs' hr'
  have remainingSize : remaining.size ≤ remaining := Nat.size_le.mpr Nat.lt_two_pow_self
  have entrySize := (tableEndpointIndices_size_le hStored).trans
    (tableMachineStream_length_le u v w chart m entries r)
  change polynomial.size + root.size ≤ input.length at entrySize
  have shared := tableEndpointPrefix_length_le u v w chart m entries r
  have full : header.length =
      (tableEndpointPrefix input).length + 2 * (start.size + polynomial.size + root.size) + 6 := by
    simp only [header, tableEndpointBase, pair_length, List.length_append, Nat.size_eq_bits_len,
      List.length_nil]
    omega
  have pivotSize : (pivot.val + 1).size ≤ 2 * n + 2 := by
    have d := size_multiply_bound 2 (n * n)
    have n' := size_multiply_bound n n
    have s : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
    have two : (2 : ℕ).size = 2 := by decide
    have here := Nat.size_le_size (Nat.succ_le_of_lt pivot.isLt)
    change (pivot.val + 1).size ≤ d[n].size at here
    rw [two] at d
    omega
  have scaleSize : scale.size ≤ spacing.size + (pivot.val + 1).size + requested.size := by
    exact (size_multiply_bound _ _).trans (by
      have := size_multiply_bound spacing (pivot.val + 1)
      omega)
  have nFit : 2 * n ≤ input.length := by
    rw [encodeTableBit_lengths]
    omega
  have clip : word.length ≤ 2 + endpointSpace := fits.trans (max_le (by omega) (by omega))
  unfold tableFrameBudget
  simp only [phasedRecordFrame, packedOracleWorkerPayload, context, tableWorkerContext, pair_length,
    List.length_cons, List.length_nil, Nat.size_eq_bits_len]
  change (tableEndpointPrefix input).length ≤ input.length at shared
  omega

end Sandwich
