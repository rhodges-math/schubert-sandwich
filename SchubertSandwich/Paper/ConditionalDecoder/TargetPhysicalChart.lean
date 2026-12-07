import SchubertSandwich.Paper.ConditionalDecoder.TargetChartReadback
import SchubertSandwich.Paper.PermutationCodes

/-! # The fixed advice represents the same balanced triple used by the slab proof -/

noncomputable section

namespace Sandwich

open Complexity Encodings PolynomialSystems Schubert.FinPermutation

attribute [local irreducible] inputDimension inputPermutation TargetChart.map
    targetDecoderMachineWord
  targetMachineChartSource targetMachineBinAt targetDecoderAdvice

local notation "d[" n "]" => (2 * (n * n))

/-- Only the physical prefix is used in reading the integer normal bins. -/
theorem targetMachineInput_bin {n L : ℕ} (triple : Fin 3 → Equiv.Perm (Fin n)) (c : TargetChart n)
    (m : Fin d[n] → Fin (targetRadiusExponent d[n] L + 1)) (records : List TargetAdvanceRecord)
    (address : List Bool) (i : Fin d[n]) :
    Nat.fromBitsLE (targetMachineBinAt (targetDecoderMachineWord n L
      (targetDecoderAdvice triple c m records) address) i.val) = (m i).val := by
  let x := targetDecoderMachineWord n L (targetDecoderAdvice triple c m records) address
  obtain ⟨rank, len, advice, _⟩ := targetMachineInput_fields n L (targetDecoderAdvice triple c m
    records) address
  change targetMachineRank x = n at rank
  change targetMachineLengthWord x = L.bits at len
  change targetMachineAdviceWord x = targetDecoderAdvice triple c m records at advice
  have hd : targetMachineDimension x = d[n] := by rw [targetMachineDimension, rank]
  have bins : targetMachineBinWord x = targetBinCode m := by
    simp only [targetMachineBinWord, advice, targetDecoderAdvice, pairFst_pair, pairSnd_pair]
  change Nat.fromBitsLE (targetMachineBinAt x i.val) = _
  rw [targetMachineBinAt, hd, len, Nat.fromBitsLE_bits, bins]
  simpa only [fixedFieldValue, LinearProgramming.binValLE_eq_fromBitsLE] using
    targetBinCode_read m i

private theorem chartReadback_transport {n : ℕ} (z : List Bool) (hn : 1 ≤ n)
    (triple : Fin 3 → Equiv.Perm (Fin n))
    (bal : length (triple 2) = length (triple 0) + length (triple 1)) (c : TargetChart n)
    (hZ : inputDimension z = n) (hz : ValidPermutationTriple z)
    (hpermutation : ∀ i, HEq (inputPermutation i z hz) (triple i)) :
    ∃ (p : TargetRationalProgram c.Free) (lits : RationalProgramLiterals p)
      (out : Fin d[n] → Fin p.size) (Dout : Fin d[n] → c.Free → Fin p.size),
      p.size ≤ (1 + 8 * c.freeCount) * (512 * (n + 1) ^ 5) ∧ p.Valid Set.univ 4 ∧
      TargetSlabProgramRep p (fun j => (compiledChartLower c j : ℝ))
        (c.map (triple 0) (triple 1) (triple 2) bal) out Dout ∧
      ∀ {L : ℕ} (source : List Bool)
        (m : Fin d[n] → Fin (targetRadiusExponent d[n] L + 1)),
        targetMachineChartSource source = pair z c.code →
        targetMachineDimension source = d[n] →
        Nat.fromBitsLE (targetMachineLengthWord source) = L →
        (∀ i : Fin d[n], Nat.fromBitsLE (targetMachineBinAt source i.val) = (m i).val) →
        TargetSlabReadback source p c.freeOrder lits (compiledChartLower c) out Dout m := by
  subst n
  have equal : (fun i => inputPermutation i z hz) = triple :=
    funext (fun i => eq_of_heq (hpermutation i))
  subst triple
  have hb : inputIsBalanced z := (inputIsBalanced_iff z hz).mpr bal
  obtain ⟨p, lits, out, Dout, size, valid, rep, read⟩ := targetChartReadback_exists z hz hb hn c
  refine ⟨p, lits, out, Dout, size, valid, rep, ?_⟩
  intro L source m hsource hdim hlen hbins
  exact read source m hsource hdim hlen hbins

/-- One proof-derived chart program suffices for all schedules, bit requests and slab starts. -/
theorem targetPhysicalChart_exists {n : ℕ} (hn : 2 ≤ n) (triple : Fin 3 → Equiv.Perm (Fin n))
    (bal : length (triple 2) = length (triple 0) + length (triple 1)) (c : TargetChart n) :
    ∃ (p : TargetRationalProgram c.Free) (lits : RationalProgramLiterals p)
      (out : Fin d[n] → Fin p.size) (Dout : Fin d[n] → c.Free → Fin p.size),
      p.size ≤ (1 + 8 * c.freeCount) * (512 * (n + 1) ^ 5) ∧ p.Valid Set.univ 4 ∧
      TargetSlabProgramRep p (fun j => (compiledChartLower c j : ℝ))
        (c.map (triple 0) (triple 1) (triple 2) bal) out Dout ∧
      ∀ {L : ℕ} (m : Fin d[n] → Fin (targetRadiusExponent d[n] L + 1))
        (records : List TargetAdvanceRecord) (address : List Bool),
        TargetSlabReadback (targetDecoderMachineWord n L (targetDecoderAdvice triple c m
          records) address)
          p c.freeOrder lits (compiledChartLower c) out Dout m := by
  let z := encodeTriple (List.ofFn fun i => (triple 0 i).val)
    (List.ofFn fun i => (triple 1 i).val) (List.ofFn fun i => (triple 2 i).val)
  have hz : ValidPermutationTriple z := validPermutationTriple_encodeTriple_ofFn triple
  have hdim : inputDimension z = n := by
    unfold z inputDimension
    rw [tripleListLength_encodeTriple _ _ _ (by decide : 0 < 3)]
    simp only [listOf_zero, List.length_ofFn]
  obtain ⟨p, lits, out, Dout, size, valid, rep, read⟩ := chartReadback_transport z (by omega)
    triple bal c
    hdim hz (fun i => inputPermutation_inputCode_ofFn_heq triple i hz)
  refine ⟨p, lits, out, Dout, size, valid, rep, ?_⟩
  intro L m records address
  let x := targetDecoderMachineWord n L (targetDecoderAdvice triple c m records) address
  obtain ⟨rank, len, _, _⟩ := targetMachineInput_fields n L (targetDecoderAdvice triple c m
    records) address
  have hx : targetMachineDimension x = d[n] := by rw [targetMachineDimension, rank]
  exact read x m (targetMachineChartSource_spec (by omega) triple c m records address) hx
    (by rw [len, Nat.fromBitsLE_bits]) (targetMachineInput_bin triple c m records address)

end Sandwich
