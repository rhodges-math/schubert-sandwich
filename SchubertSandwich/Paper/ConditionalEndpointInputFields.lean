import SchubertSandwich.Paper.ConditionalEndpointSpecification
import SchubertSandwich.Paper.ConditionalDecoder.TargetPhysicalPrefix
import SchubertSandwich.RelativizedClasses.Lengths
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.DirectoryNatArithmetic

/-! # Parsing the compact parameters of an endpoint request -/

namespace Sandwich

open Complexity Encodings RelativizedClasses

local notation "d[" n "]" => (2 * (n * n))

private def endpointDropPairs : ℕ → List Bool → List Bool
  | 0, x => x
  | k + 1, x => endpointDropPairs k (pairSnd x)

private theorem endpointDropPairs_mem_FP (k : ℕ) : endpointDropPairs k ∈ FP := by
  induction k with
  | zero => exact id_mem_FP
  | succ k ih => exact mem_FP_comp pairSnd_mem_FP ih

/-- Recover the balanced triple, chart and bin fields using the chart compiler's input order. -/
def endpointMachineSource (x : List Bool) : List Bool :=
  let rank := pairFst x
  let L := targetMachineLengthWord x
  let triple := pairFst (endpointDropPairs 2 x)
  let chart := unpackTableChart rank.length (pairFst (endpointDropPairs 3 x))
  let bins := pairFst (endpointDropPairs 4 x)
  pair rank (pair L (pair (pair triple (pair chart (pair bins (bitstringListCode [])))) []))

/-- The chart source has polynomial length and retains just compact input fields. -/
theorem endpointMachineSource_mem_FP : endpointMachineSource ∈ FP := by
  let field k := mem_FP_comp (endpointDropPairs_mem_FP k) pairFst_mem_FP
  exact mem_FP_pair pairFst_mem_FP (mem_FP_pair targetMachineLengthWord_mem_FP
    (mem_FP_pair (mem_FP_pair (field 2) (mem_FP_pair
      (unpackTableChart_mem_FP targetMachineRank_unary (field 3))
      (mem_FP_pair (field 4) (constFn_mem_FP (bitstringListCode []))))) (constFn_mem_FP [])))

/-- The decoded chart source only depends on the first five fields. -/
theorem endpointMachineSource_suffix (rank len triple chart bins first second : List Bool) :
    endpointMachineSource (pair rank (pair len (pair triple (pair chart (pair bins first))))) =
      endpointMachineSource (pair rank (pair len (pair triple (pair chart (pair bins second)))))
        := by
  simp only [endpointMachineSource, endpointDropPairs, targetMachineLengthWord, pairFst_pair,
    pairSnd_pair]

/-- The block start and the two output indices use three final binary fields. -/
def endpointMachineIndex (field : ℕ) (x : List Bool) : ℕ :=
  Nat.fromBitsLE (pairFst (endpointDropPairs (5 + field) x))

/-- One of the three binary fields is read without allocating a unary index. -/
theorem endpointMachineIndex_directory (field : ℕ) : DirectoryNat (endpointMachineIndex field) :=
  .read (mem_FP_comp (endpointDropPairs_mem_FP (5 + field)) pairFst_mem_FP)

/-- Reading the block start does not inspect either root index or the digit request. -/
theorem endpointMachineIndex_zero (rank len triple chart bins : List Bool) (start : ℕ)
    (rest : List Bool) :
    endpointMachineIndex 0 (pair rank (pair len (pair triple (pair chart (pair bins
      (pair start.bits rest)))))) = start := by
  simp only [endpointMachineIndex, endpointDropPairs, pairFst_pair, pairSnd_pair,
    Nat.fromBitsLE_bits]

/-- The sign or signed place-value request follows the eight delimited fields. -/
def endpointMachineBitRequest : List Bool → List Bool := endpointDropPairs 8

/-- The requested place-value word is an input suffix. -/
theorem endpointMachineBitRequest_mem_FP : endpointMachineBitRequest ∈ FP :=
  endpointDropPairs_mem_FP 8

/-- The parsed request reconstructs the exact internal chart with zero radial signs. -/
theorem endpointMachineSource_spec {n L : ℕ} (hn : 2 ≤ n)
    (u v w : Equiv.Perm (Fin n)) (chart : TargetChart n)
    (bins : Fin d[n] → Fin (targetRadiusExponent d[n] L + 1))
    (start polynomial root : ℕ) (request : DyadicBitRequest) :
    let word := encodeEndpointBit u v w chart bins start polynomial root request
    endpointMachineSource word =
      targetDecoderMachineWord n L (targetDecoderAdvice ![u, v, w] chart.normalizedSigns bins [])
        [] ∧
      endpointMachineIndex 0 word = start ∧ endpointMachineIndex 1 word = polynomial ∧
      endpointMachineIndex 2 word = root ∧ endpointMachineBitRequest word = request.code := by
  simp [encodeEndpointBit, endpointMachineSource, endpointDropPairs, endpointMachineIndex,
    endpointMachineBitRequest, targetMachineLengthWord, targetDecoderMachineWord,
      targetDecoderAdvice,
    Nat.fromBitsLE_bits, unaryList, unpackTableChart_code hn]

/-- The bit-request suffix is the only field whose length is unrestricted. -/
theorem encodeEndpointBit_length {n L : ℕ} (u v w : Equiv.Perm (Fin n)) (chart : TargetChart n)
    (bins : Fin d[n] → Fin (targetRadiusExponent d[n] L + 1))
    (start polynomial root : ℕ) (request : DyadicBitRequest) :
    (encodeEndpointBit u v w chart bins start polynomial root request).length =
      2 * (n + L.size + 3 * n * Nat.clog 2 (n + 1) + (tableChartCode chart).length +
        d[n] * targetBinWidth d[n] L + start.size + polynomial.size + root.size) + 16 +
      request.code.length := by
  simp only [encodeEndpointBit, pair_length, unaryList, List.length_replicate,
    length_fixedPermutationBits, targetBinCode_length, ← Nat.size_eq_bits_len]
  omega

end Sandwich
