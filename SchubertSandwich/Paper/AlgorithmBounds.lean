import SchubertSandwich.Paper.RawPredicateFP
import SchubertSandwich.Paper.RawBoundaryCounts
import SchubertSandwich.Paper.DiscrepancyParameters
import SchubertSandwich.Paper.BitSampling
import SchubertSandwich.Encodings.UnaryBounds
import SchubertSandwich.RelativizedClasses.Advice

/-! # Exact verifier lengths and polynomial running time -/

noncomputable section

namespace Sandwich

open CompactIncidence Complexity RelativizedClasses
open scoped Classical

/-- Balanced inputs use the prescribed dyadic fields and polynomial-time length functions. -/
theorem seedWitnessLengths_spec :
  (∀ y : List Bool, NontrivialCode y →
    let n := inputRank y
    let s := inputAccuracy y
    rawWitnessLength y = coordinateDimension n * sourcePrecision n s +
      Nat.clog 2 (coefficientCap n) ∧
    rawSeedLength y = coordinateDimension n * targetCoordinateBits n s ∧
    0 < targetCoordinateBits n s ∧
    (2 : ℝ) ^ sourcePrecision n s = (sourceMesh n s : ℝ)⁻¹ ∧
    (2 : ℝ) ^ targetCoordinateBits n s = 2 * beta n / (targetMesh n s : ℝ) ∧
    Function.Bijective (fun bits : Fin (rawSeedLength y) → Bool =>
      targetIndexOfBits n s (List.ofFn bits))) ∧
  UnaryFn rawSeedLength ∧ UnaryFn rawWitnessLength ∧
  (∃ C k : ℕ, ∀ y : List Bool,
    rawSeedLength y + rawWitnessLength y ≤ C * (y.length + 1) ^ k) := by
  refine ⟨?_, rawSeedLength_unary, rawWitnessLength_unary,
    Encodings.unaryFn_sum_power_bound rawSeedLength_unary rawWitnessLength_unary⟩
  intro y hy
  dsimp only
  rw [rawWitnessLength_of_nontrivial hy, rawSeedLength_of_nontrivial hy]
  have hbits : 0 < targetCoordinateBits (inputRank y) (inputAccuracy y) := by
    unfold targetCoordinateBits targetPrecision
    have h := sourcePrecision_admissible (inputRank y) (inputAccuracy y)
    have hfive := h.1
    have hbox := h.2.1
    omega
  refine ⟨rfl, rfl, hbits, by rw [sourceMesh_cast, inv_inv], ?_,
    targetIndexOfBits_bijective _ _⟩
  have hη : (0 : ℝ) < targetMesh (inputRank y) (inputAccuracy y) := by
    exact_mod_cast targetMesh_pos (inputRank y) (inputAccuracy y)
  apply (eq_div_iff hη.ne').mpr
  have hn : 0 < inputRank y := by have := hy.2; omega
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using target_grid_side hn (inputAccuracy y)

/-- Short inputs, invalid lengths, slot rejection, and padding follow the same witness rules. -/
theorem degenerateInputs_spec :
  (∀ y : List Bool, ValidCode y → inputRank y = 1 →
    rawSeedLength y = 0 ∧ rawWitnessLength y = 1 ∧
      ∀ seed witness : List Bool,
        (rawLower (verifierCode y seed witness) = true ↔ seed = [] ∧ witness = [false]) ∧
        (rawUpper (verifierCode y seed witness) = true ↔ seed = [] ∧ witness = [false])) ∧
  (∀ y : List Bool, ¬BalancedCode y →
    rawSeedLength y = 0 ∧ rawWitnessLength y = 1 ∧
      ∀ seed witness : List Bool, rawLower (verifierCode y seed witness) = false ∧
        rawUpper (verifierCode y seed witness) = false) ∧
  (∀ y seed witness : List Bool,
    (seed.length ≠ rawSeedLength y ∨ witness.length ≠ rawWitnessLength y) →
    rawLower (verifierCode y seed witness) = false ∧
      rawUpper (verifierCode y seed witness) = false) ∧
  (∀ y seed witness : List Bool, 2 ≤ inputRank y →
    coefficientCap (inputRank y) ≤ slotOfWitnessBits (inputRank y) (inputAccuracy y) witness →
      rawLower (verifierCode y seed witness) = false ∧
        rawUpper (verifierCode y seed witness) = false) ∧
  (∀ (m extra : ℕ) (R : Fin m → Bool),
    ((Finset.univ : Finset (Fin (m + extra) → Bool)).filter
      (fun T => (List.ofFn T).take m = List.ofFn R)).card = 2 ^ extra) ∧
  (∀ (V : Language) (length : List Bool → ℕ) (x : List Bool) (extra : ℕ),
    witnessCount V (length x) x =
      witnessCount (zeroPaddedVerifier length V) (length x + extra) x) :=
  ⟨raw_rank_one_exact, raw_rejection_exact, raw_reject_wrong_length, raw_reject_slot,
    seedExtensions_card, witnessCount_zeroPadding⟩

end Sandwich
