import SchubertSandwich.Paper.ConditionalDecoder.RecordResourceBounds
import SchubertSandwich.Paper.ConditionalTargetCharts
import SchubertSandwich.Encodings.FixedPermutations

/-! # Exactly the data used by the indexed table decoder -/

namespace Sandwich

open Complexity Encodings

local notation "d[" n "]" => (2 * (n * n))

/-- The semicircle signs and the optional fixed radial coordinate. -/
def TargetChart.code {n : ℕ} (c : TargetChart n) : List Bool :=
  pair (List.ofFn c.negative) (match c.face with
    | none => [false]
    | some (i, upper) => true :: upper :: i.val.val.bits)

/-- Every chart has one sign per source coordinate and at most one short face field. -/
theorem TargetChart.code_length_le {n : ℕ} (c : TargetChart n) :
    c.code.length ≤ 2 * d[n] + d[n].size + 4 := by
  unfold TargetChart.code
  rw [pair_length, List.length_ofFn]
  cases h : c.face with
  | none => simp; omega
  | some face =>
    obtain ⟨i, upper⟩ := face
    have hi := Nat.size_le_size i.val.isLt.le
    have hbits := (Nat.size_eq_bits_len i.val.val).symm
    simp only [List.length_cons]
    omega

/-- Each normal bin has the same binary width, computed from the common exponent bound. -/
def targetBinWidth (d L : ℕ) : ℕ := (targetRadiusExponent d L + 1).size

/-- The normal bin table is a row of compact fields, with no truth-table bits. -/
def targetBinCode {d L : ℕ} (m : Fin d → Fin (targetRadiusExponent d L + 1)) : List Bool :=
  fixedFieldsBits (targetBinWidth d L) d (fun i =>
    ⟨(m i).val, (m i).isLt.trans (Nat.lt_size_self (targetRadiusExponent d L + 1))⟩)

/-- There are precisely d fixed-width fields. -/
theorem targetBinCode_length {d L : ℕ} (m : Fin d → Fin (targetRadiusExponent d L + 1)) :
    (targetBinCode m).length = d * targetBinWidth d L :=
  length_fixedFieldsBits _ _ _

/-- Reading a normal bin recovers its original exponent. -/
theorem targetBinCode_read {d L : ℕ} (m : Fin d → Fin (targetRadiusExponent d L + 1)) (i : Fin d) :
    fixedFieldValue (targetBinWidth d L) (targetBinCode m) i.val = (m i).val := by
  have h := fixedFields_fixedFieldsBits (targetBinWidth d L) d (fun j : Fin d =>
    (⟨(m j).val, (m j).isLt.trans (Nat.lt_size_self (targetRadiusExponent d L + 1))⟩ :
      Fin (2 ^ targetBinWidth d L)))
  exact congrArg (fun result => (result i).val) h

/-- Store just the triple, chart, bins and the endpoint or small-gap records. -/
def targetDecoderAdvice {n L : ℕ} (triple : Fin 3 → Equiv.Perm (Fin n)) (c : TargetChart n)
    (m : Fin d[n] → Fin (targetRadiusExponent d[n] L + 1)) (records : List TargetAdvanceRecord)
      : List Bool :=
  pair (fixedPermutationBits triple) (pair c.code (pair (targetBinCode m)
    (bitstringListCode (records.map TargetAdvanceRecord.code))))

/-- The fixed input shares all metadata fields and leaves only the address bits free. -/
def targetDecoderPrefix (rank length : ℕ) (advice : List Bool) : List Bool :=
  pair (unaryList rank) (pair length.bits (pair advice []))

/-- The saved prefix depends only on the rank, table length and advice. -/
theorem targetDecoderPrefix_length (rank length : ℕ) (advice : List Bool) :
    (targetDecoderPrefix rank length advice).length = 2 * rank + 2 * length.size + 2 *
      advice.length + 6 := by
  simp [targetDecoderPrefix, unaryList, pair_length, Nat.size_eq_bits_len]
  omega

end Sandwich
