import SchubertSandwich.Paper.ConditionalDecoder.TargetDecoderCircuitAssembly
import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.PhasedRecordProgram

/-! # A table-bit program and its bounded-space language -/

namespace Sandwich

open Complexity Encodings RelativizedClasses Schubert.FinPermutation

local notation "d[" n "]" => (2 * (n * n))

/-- The input holds the rank, description, and fixed-width most-significant-bit-first address. -/
def encodeTableBit {ell : ℕ} (rank : ℕ) (description : List Bool) (r : Fin (2 ^ ell)) : List Bool :=
  pair (unaryList rank) (pair description (List.ofFn (targetAddress r)))

/-- Lemma 6.34 in the packed deterministic program model. Its local transitions are in FP,
and its full saved stack on a correctly described input has polynomial size. -/
def TargetTableBit : Prop :=
  ∃ (b : Polynomial ℕ) (program : RecordWordProgram) (advicePower spacePower : ℕ),
    program.boot ∈ FP ∧ program.action ∈ FP ∧ program.index ∈ FP ∧ program.resume ∈ FP ∧
    (∀ n ≥ 2, Nat.clog 2 (100 * n) + 4 ≤ b.eval n) ∧
    ∀ {n ell : ℕ}, 2 ≤ n → 0 < ell → ∀ a : Fin (2 ^ ell) → Bool,
      let t : Fin d[n] → ℝ := targetFromBits (b.eval n) a
      let τ := encodedTargetRadius (b.eval n) d[n] (2 ^ ell)
      (∃ (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v),
        NearPolarExceptional u v w bal τ t) →
      ∃ desc : List Bool, desc.length ≤ (n + ell) ^ advicePower ∧
        ∀ r : Fin (2 ^ ell), ∃ frame,
          program.boot (encodeTableBit n desc r) = true :: frame ∧
          RecordEvaluates program.controller frame (a r) ∧
          ∀ time, ((program.controller.advance^[time] (.running frame [])).code id).length ≤
            (n + ell) ^ spacePower

/-- Reduce the capped language TableBitOne to the chosen PSPACE-complete language and
hardwire the description using the fixed-arity construction. -/
theorem conditionalIndex_of_tableBit (tableBit : TargetTableBit) : TargetDecoderCircuit := by
  obtain ⟨b, program, advicePower, spacePower, boot, step, index, resume, rank, readout⟩ := tableBit
  let bound : Polynomial ℕ := Polynomial.X ^ spacePower + Polynomial.X + 2
  let tableBitOne : Language := CappedWordIteration (recordWordRound program.normalized) bound
  have boundEval (m : ℕ) : bound.eval m = m ^ spacePower + m + 2 := by simp [bound]
  have space : tableBitOne ∈ PSPACE :=
    program.capped_mem_PSPACE bound boot step index resume (fun m => by
      rw [boundEval]; omega)
  apply targetDecoderCircuit_of_pspaceReadout space b (max 1 advicePower + 3) rank
  intro n ell hn he a
  dsimp only
  intro near
  obtain ⟨desc, hdesc, correct⟩ := readout hn he a near
  let fixed := pair (unaryList n) (pair desc [])
  have hl : fixed.length + ell = 2 * n + 2 * desc.length + 4 + ell := by
    simp only [fixed, pair_length, unaryList, List.length_replicate, List.length_nil]
    omega
  have hlength : fixed.length + ell ≤ (n + ell) ^ (max 1 advicePower + 3) := by
    let X := n + ell
    let power := max 1 advicePower
    have hx : 3 ≤ X := by dsimp [X]; omega
    have ha := hdesc.trans (Nat.pow_le_pow_right (by omega : 0 < X) (le_max_right 1 advicePower))
    have hb : X ≤ X ^ power := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < X)
        (le_max_left 1 advicePower)
    change desc.length ≤ (n + ell) ^ power at ha
    change n + ell ≤ (n + ell) ^ power at hb
    rw [hl, pow_add]
    have hc : 8 ≤ X ^ 3 := (by decide : 8 ≤ 3 ^ 3).trans (Nat.pow_le_pow_left hx 3)
    exact (show 2 * n + 2 * desc.length + 4 + ell ≤ X ^ power * 8 by dsimp [X]; omega).trans
      (Nat.mul_le_mul_left _ hc)
  refine ⟨fixed, hlength, fun r => ?_⟩
  have hword : fixed ++ List.ofFn (targetAddress r) = encodeTableBit n desc r := by
    simp only [fixed, encodeTableBit, pair, List.append_nil, List.append_assoc]
  rw [hword]
  obtain ⟨frame, hboot, hrun, fits⟩ := correct r
  refine program.capped_correct bound hboot hrun fun time => (fits time).trans ?_
  rw [boundEval]
  have hinput : n + ell ≤ (encodeTableBit n desc r).length := by
    rw [← hword, List.length_append, List.length_ofFn, hl]
    omega
  exact (Nat.pow_le_pow_left hinput _).trans (by omega)

end Sandwich
