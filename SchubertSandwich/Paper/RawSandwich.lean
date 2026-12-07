import SchubertSandwich.Paper.RawPointwise
import SchubertSandwich.Paper.DiscrepancyCounts
import SchubertSandwich.Paper.CountingVerifier

/-! # The count sandwich for the raw predicates

The pointwise event bounds and the decoder range estimate yield simultaneous
counting equality for most seeds.
-/

namespace Sandwich

open Encodings CubeCovers CompactIncidence RelativizedClasses
open scoped Classical

/-- Every raw input has the full binary count sandwich, including the rejection branches. -/
theorem raw_sandwich_counts (y : List Bool) :
    let c := wireCoefficient y
    let L := fun seed : Fin (rawSeedLength y) → Bool =>
      acceptedBits (fun bits => rawLower (verifierCode y (List.ofFn seed) bits))
        (rawWitnessLength y)
    let U := fun seed : Fin (rawSeedLength y) → Bool =>
      acceptedBits (fun bits => rawUpper (verifierCode y (List.ofFn seed) bits))
        (rawWitnessLength y)
    (∀ seed, L seed ⊆ U seed ∧ (L seed).card ≤ c ∧ c ≤ (U seed).card) ∧
    (∑ seed, ((U seed \ L seed).card : ℝ)) / (2 : ℝ) ^ rawSeedLength y ≤
      ((2 : ℝ) ^ inputAccuracy y)⁻¹ ∧
    1 - ((2 : ℝ) ^ inputAccuracy y)⁻¹ ≤
      (((Finset.univ : Finset (Fin (rawSeedLength y) → Bool)).filter
        (fun seed => (L seed).card = c ∧ (U seed).card = c)).card : ℝ) /
          (2 : ℝ) ^ rawSeedLength y := by
  let L := fun seed : Fin (rawSeedLength y) → Bool =>
    acceptedBits (fun bits => rawLower (verifierCode y (List.ofFn seed) bits))
      (rawWitnessLength y)
  let U := fun seed : Fin (rawSeedLength y) → Bool =>
    acceptedBits (fun bits => rawUpper (verifierCode y (List.ofFn seed) bits))
      (rawWitnessLength y)
  have hpoint := raw_sandwich_pointwise y
  have hmean := raw_gap_average_le y
  refine ⟨hpoint, hmean, ?_⟩
  have hprob := one_sub_gap_average_le_equality_fraction (𝕜 := ℝ)
    L U (wireCoefficient y) (fun seed => (hpoint seed).1)
    (fun seed => (hpoint seed).2.1) (fun seed => (hpoint seed).2.2)
  have hcard : (Fintype.card (Fin (rawSeedLength y) → Bool) : ℝ) =
      (2 : ℝ) ^ rawSeedLength y := by
    simp only [card_binary_functions, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcard] at hprob
  exact (sub_le_sub_left hmean 1).trans hprob

/-- Both counts equal Schubert on at least the prescribed fraction of seeds. -/
theorem joint_seed_success (x : List Bool) (s : ℕ) :
    let y := accuracyPair x s
    1 - ((2 : ℝ) ^ s)⁻¹ ≤ seedFraction (rawSeedLength y)
      (fun R => countOnSeed (countingVerifier rawLower) rawWitnessLength y R = schubert x ∧
        countOnSeed (countingVerifier rawUpper) rawWitnessLength y R = schubert x) := by
  have h := (raw_sandwich_counts (accuracyPair x s)).2.2
  simpa only [seedFraction, countOnSeed, witnessCount_countingVerifier,
    wireCoefficient_accuracyPair, inputAccuracy_accuracyPair] using h

/-- The lower verifier alone counts exactly on at least the jointly successful fraction. -/
theorem lower_seed_success (x : List Bool) (s : ℕ) :
    1 - ((2 : ℝ) ^ s)⁻¹ ≤ seedFraction (rawSeedLength (accuracyPair x s))
      (fun R => countOnSeed (countingVerifier rawLower) rawWitnessLength
        (accuracyPair x s) R = schubert x) := by
  refine (joint_seed_success x s).trans ?_
  unfold seedFraction
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro R hR
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR ⊢
  exact hR.1

end Sandwich
