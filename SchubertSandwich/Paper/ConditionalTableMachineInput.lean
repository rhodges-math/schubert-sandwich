import SchubertSandwich.Paper.ConditionalEndpointInputFields
import SchubertSandwich.Paper.ConditionalTableBitSpecification
import SchubertSandwich.Paper.ConditionalTableDescription
import SchubertSandwich.Paper.ConditionalDecoder.TargetLexicographicAddress

/-! # Fixed metadata, untagged entry stream, and target digit for TableBit -/

namespace Sandwich

open Complexity Encodings RelativizedClasses

local notation "d[" n "]" => (2 * (n * n))

private abbrev description (word : List Bool) : List Bool := pairFst (pairSnd word)
private theorem description_mem_FP : description ∈ FP := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP

private abbrev tableDescTail (word : List Bool) : List Bool := pairSnd (description word)
private theorem tableDescTail_mem_FP : tableDescTail ∈ FP :=
  mem_FP_comp (g := pairSnd) description_mem_FP pairSnd_mem_FP

/-- The untagged suffix is shared by every recursive record. -/
def tableMachineRecords (word : List Bool) : List Bool :=
  pairSnd (pairSnd (pairSnd (tableDescTail word)))

/-- The entry stream is a fixed projection of the original description. -/
theorem tableMachineRecords_mem_FP : tableMachineRecords ∈ FP :=
  mem_FP_comp (mem_FP_comp (mem_FP_comp tableDescTail_mem_FP pairSnd_mem_FP) pairSnd_mem_FP)
    pairSnd_mem_FP

/-- Encode the common prefix of an endpoint request, with the indices and requested bit omitted. -/
def tableEndpointPrefix (word : List Bool) : List Bool :=
  let tail := tableDescTail word
  pair (pairFst word) (pair (pairFst (description word)) (pair (pairFst tail)
    (pair (pairFst (pairSnd tail)) (pair (pairFst (pairSnd (pairSnd tail))) []))))

/-- The endpoint prefix contains no copy of the record list. -/
theorem tableEndpointPrefix_mem_FP : tableEndpointPrefix ∈ FP := by
  let D := description_mem_FP
  let t := tableDescTail_mem_FP
  let step₁ := mem_FP_comp t pairSnd_mem_FP
  let step₂ := mem_FP_comp step₁ pairSnd_mem_FP
  exact mem_FP_pair pairFst_mem_FP (mem_FP_pair (mem_FP_comp D pairFst_mem_FP)
    (mem_FP_pair (mem_FP_comp t pairFst_mem_FP) (mem_FP_pair (mem_FP_comp step₁ pairFst_mem_FP)
      (mem_FP_pair (mem_FP_comp step₂ pairFst_mem_FP) (constFn_mem_FP [])))))

/-- Decode the most-significant-first address to the one-based digit used in the paper. -/
def tableMachineDigit (word : List Bool) : ℕ := Nat.fromBitsLE (pairSnd (pairSnd word)).reverse + 1

/-- The binary encoding of the one-based digit needs one reversal and increment. -/
theorem tableMachineDigit_directory : DirectoryNat tableMachineDigit :=
  (DirectoryNat.read (mem_FP_comp (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP) reverse_mem_FP)).add
    (.constant 1)

/-- The requested digit is the index decoded from the fixed-width big-endian source address. -/
theorem tableMachineDigit_spec {ell : ℕ} (n : ℕ) (desc : List Bool) (r : Fin (2 ^ ell)) :
    tableMachineDigit (encodeTableBit n desc r) = r.val + 1 := by
  simp only [tableMachineDigit, encodeTableBit, pairSnd_pair]
  congr 1
  rw [targetAddress_reverse_eq r, Nat.fromBitsLE_toBitsLE r.isLt]

/-- The scan sees exactly the concatenated untagged entries. -/
theorem tableMachineRecords_spec {n L ell : ℕ} (triple : Fin 3 → Equiv.Perm (Fin n))
    (chart : TargetChart n) (m : Fin d[n] → Fin (targetRadiusExponent d[n] L + 1))
    (entries : List TargetAdvanceRecord) (r : Fin (2 ^ ell)) :
    tableMachineRecords (encodeTableBit n (targetTableDescription triple chart m entries) r) =
      entries.flatMap TargetAdvanceRecord.tableCode := by
  simp only [tableMachineRecords, tableDescTail, description, encodeTableBit,
    targetTableDescription,
    pairFst_pair, pairSnd_pair]

/-- The shared endpoint header is the rank followed by four fixed description fields. -/
theorem tableEndpointPrefix_fields {n L ell : ℕ} (triple : Fin 3 → Equiv.Perm (Fin n))
    (chart : TargetChart n) (m : Fin d[n] → Fin (targetRadiusExponent d[n] L + 1))
    (entries : List TargetAdvanceRecord) (r : Fin (2 ^ ell)) :
    tableEndpointPrefix (encodeTableBit n (targetTableDescription triple chart m entries) r) =
      pair (unaryList n) (pair L.bits (pair (fixedPermutationBits triple) (pair
        (tableChartCode chart) (pair (targetBinCode m) [])))) := by
  simp only [tableEndpointPrefix, tableDescTail, description, encodeTableBit,
    targetTableDescription,
    pairFst_pair, pairSnd_pair]

/-- The common prefix and four variable fields form the canonical endpoint input. -/
theorem tableEndpointPrefix_append {n L ell : ℕ}
    (u v w : Equiv.Perm (Fin n)) (chart : TargetChart n)
    (m : Fin d[n] → Fin (targetRadiusExponent d[n] L + 1))
    (entries : List TargetAdvanceRecord) (r : Fin (2 ^ ell)) (s p j : ℕ)
    (request : DyadicBitRequest) :
    tableEndpointPrefix (encodeTableBit n (targetTableDescription ![u, v, w] chart m entries) r) ++
      pair s.bits (pair p.bits (pair j.bits request.code)) = encodeEndpointBit u v w chart m s p j
        request := by
  simp only [tableEndpointPrefix, tableDescTail, description, encodeTableBit,
    targetTableDescription,
    encodeEndpointBit, pairFst_pair, pairSnd_pair]
  simp only [pair, List.append_assoc, List.append_nil]

/-- The shared parameters decode to the same source for every endpoint call on the input. -/
theorem tableEndpointSource_spec {n L ell : ℕ} (hn : 2 ≤ n)
    (u v w : Equiv.Perm (Fin n)) (chart : TargetChart n)
    (m : Fin d[n] → Fin (targetRadiusExponent d[n] L + 1))
    (entries : List TargetAdvanceRecord) (r : Fin (2 ^ ell)) :
    endpointMachineSource (tableEndpointPrefix
      (encodeTableBit n (targetTableDescription ![u, v, w] chart m entries) r)) =
      targetDecoderMachineWord n L (targetDecoderAdvice ![u, v, w] chart.normalizedSigns m []) []
        := by
  simp only [tableEndpointPrefix, tableDescTail, description, encodeTableBit,
    targetTableDescription,
    pairFst_pair, pairSnd_pair]
  have h := (endpointMachineSource_spec hn u v w chart m 0 0 0 .sign).1
  rw [← h]
  exact endpointMachineSource_suffix _ _ _ _ _ _ _

end Sandwich
