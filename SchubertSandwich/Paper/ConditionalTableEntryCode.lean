import SchubertSandwich.Encodings.PositiveIntegers
import SchubertSandwich.Paper.ConditionalDecoder.TargetAdvice
import SchubertSandwich.RelativizedClasses.IndexedReadout.Words.BinaryAddressArithmetic

/-! # The self-delimiting entries in the table-bit description -/

namespace Sandwich

open Encodings Complexity RelativizedClasses

/-- Indices use a unary digit count, a zero separator, and the big-endian binary digits.
Zero has the single digit zero. -/
def tableIndexCode (value : ℕ) : List Bool :=
  if value = 0 then [true, false, false] else positiveIntCode value

/-- Decode the first index and return the unconsumed part of the description. -/
def readTableIndex (code : List Bool) : ℕ × List Bool :=
  (Nat.fromBitsLE (positiveDigits code).reverse, positiveRemainder code)

/-- Decoding consumes exactly one index token, including the zero token. -/
theorem readTableIndex_code_append (value : ℕ) (tail : List Bool) :
    readTableIndex (tableIndexCode value ++ tail) = (value, tail) := by
  by_cases h : value = 0
  · subst value
    rfl
  · simp only [tableIndexCode, ite_eq_right h, readTableIndex, positiveDigits_code_append,
      List.reverse_reverse, Nat.fromBitsLE_bits, positiveRemainder_code_append]

/-- The index token takes at most twice the binary length plus three bits. -/
theorem tableIndexCode_length (value : ℕ) :
    (tableIndexCode value).length ≤ 2 * value.size + 3 := by
  by_cases h : value = 0
  · simp [tableIndexCode, h]
  · rw [tableIndexCode, ite_eq_right h, length_positiveIntCode, ← Nat.size_eq_bits_len]
    omega

/-- The schedule determines the entry format, so no entry tag is stored. -/
def TargetAdvanceRecord.tableCode : TargetAdvanceRecord → List Bool
  | .bit value => [value]
  | .endpoint polynomial root => tableIndexCode polynomial ++ tableIndexCode root

/-- Parse one entry with the format determined by its start and gap. -/
def readTargetTableEntry (isBit : Bool) (code : List Bool) :
    TargetAdvanceRecord × List Bool :=
  if isBit then (.bit (code.headD false), code.tail)
  else
    let (polynomial, rest) := readTableIndex code
    let (root, tail) := readTableIndex rest
    (.endpoint polynomial root, tail)

/-- Reading the format selected by the schedule consumes the encoded entry and no later bits. -/
theorem readTargetTableEntry_code_append (entry : TargetAdvanceRecord) (tail : List Bool) :
    readTargetTableEntry entry.isBit (entry.tableCode ++ tail) = (entry, tail) := by
  cases entry with
  | bit value => rfl
  | endpoint polynomial root =>
    simp only [TargetAdvanceRecord.isBit, TargetAdvanceRecord.tableCode, readTargetTableEntry,
      Bool.false_eq_true, ite_false, List.append_assoc, readTableIndex_code_append]

/-- The parsed first index in canonical binary, followed by the remaining stream. -/
def readTableIndexWord (code : List Bool) : List Bool :=
  pair (readTableIndex code).1.bits (readTableIndex code).2

/-- Parsing one token runs on the length of its encoding, irrespective of the integer value. -/
theorem readTableIndexWord_mem_FP : readTableIndexWord ∈ FP := by
  have raw := mem_FP_comp (f := positiveDigits) (g := List.reverse)
    (positiveDigits_mem_FP id_mem_FP) reverse_mem_FP
  apply mem_FP_of_eq (mem_FP_pair (binaryAddressAdd_mem_FP raw (constFn_mem_FP []))
    (positiveRemainder_mem_FP id_mem_FP))
  intro x
  change pair ((Nat.fromBitsLE (positiveDigits x).reverse + 0).bits) (positiveRemainder x) = _
  rw [Nat.add_zero]
  rfl

/-- An internal packet contains the parsed record and the unconsumed code. -/
def readTargetTableEntryWord (isBit : Bool) (code : List Bool) : List Bool :=
  pair (readTargetTableEntry isBit code).1.code (readTargetTableEntry isBit code).2

/-- The local parser's two alternatives are short polynomial-time operations. -/
theorem readTargetTableEntryWord_mem_FP {Test : List Bool → Prop}
    (hTest : FPPred Test) (Code : List Bool → List Bool) (hCode : Code ∈ FP) :
    (fun x => readTargetTableEntryWord (by classical exact decide (Test x)) (Code x)) ∈ FP := by
  classical
  let F := readTableIndexWord ∘ Code
  let G := readTableIndexWord ∘ pairSnd ∘ F
  have hF : F ∈ FP := mem_FP_comp (f := Code) (g := readTableIndexWord)
    hCode readTableIndexWord_mem_FP
  have hTail : (pairSnd ∘ F) ∈ FP := mem_FP_comp (f := F) (g := pairSnd) hF pairSnd_mem_FP
  have hG : G ∈ FP := mem_FP_comp (f := pairSnd ∘ F) (g := readTableIndexWord)
    hTail readTableIndexWord_mem_FP
  have hEndpoint := mem_FP_comp (mem_FP_pair (mem_FP_comp hF pairFst_mem_FP)
    (mem_FP_comp hG pairFst_mem_FP)) (Cobham.cons_mem_FP true)
  have hLiteral := mem_FP_comp (getBit_mem_FP hCode (UnaryFn.const 0)) (Cobham.cons_mem_FP false)
  refine mem_FP_of_eq (FPPred.ite_mem_FP hTest
    (mem_FP_pair hLiteral (drop_mem_FP hCode (UnaryFn.const 1)))
    (mem_FP_pair hEndpoint (mem_FP_comp hG pairSnd_mem_FP))) fun x => ?_
  by_cases hx : Test x
  · simp [hx, readTargetTableEntryWord, readTargetTableEntry, TargetAdvanceRecord.code]
    cases Code x <;> rfl
  · simp [hx, F, G, readTargetTableEntryWord, readTargetTableEntry, TargetAdvanceRecord.code,
      readTableIndexWord]

/-- Each entry takes at most two self-delimiting integer tokens of the recorded index width. -/
theorem TargetAdvanceRecord.tableCode_length {width : ℕ} {entry : TargetAdvanceRecord}
    (h : entry.Fits width) : entry.tableCode.length ≤ 4 * width + 6 := by
  cases entry with
  | bit _ => simp [TargetAdvanceRecord.tableCode]
  | endpoint polynomial root =>
      have hp := (tableIndexCode_length polynomial).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.size_le.mpr h.1)) 3)
      have hr := (tableIndexCode_length root).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.size_le.mpr h.2)) 3)
      simp only [TargetAdvanceRecord.tableCode, List.length_append]
      omega

/-- Concatenation incurs no tags or extra delimiters between entries. -/
theorem tableEntryList_length {width : ℕ} {entries : List TargetAdvanceRecord}
    (h : ∀ entry ∈ entries, entry.Fits width) :
    (entries.flatMap TargetAdvanceRecord.tableCode).length ≤ (4 * width + 6) * entries.length := by
  induction entries with
  | nil => simp
  | cons entry entries ih =>
      have head := TargetAdvanceRecord.tableCode_length (h entry (List.mem_cons_self ..))
      have tail := ih fun other ho => h other (List.mem_cons_of_mem _ ho)
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]
      omega

end Sandwich
