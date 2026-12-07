import SchubertSandwich.Paper.RawPointwise

/-! # Counting at a seed without a discrepant witness -/

namespace Sandwich

open CubeCovers RelativizedClasses

/-- When no common witness separates the two predicates, both counts are exact. -/
theorem exact_counts_of_no_discrepancy (x : List Bool) (s : ℕ) (seed : List Bool)
    (hseed : seed.length = rawSeedLength (accuracyPair x s))
    (hno : ∀ witness, witness.length = rawWitnessLength (accuracyPair x s) →
      rawUpper (verifierCode (accuracyPair x s) seed witness) = true →
      rawLower (verifierCode (accuracyPair x s) seed witness) = true) :
    (acceptedBits (fun witness => rawLower (verifierCode (accuracyPair x s) seed witness))
      (rawWitnessLength (accuracyPair x s))).card = schubert x ∧
    (acceptedBits (fun witness => rawUpper (verifierCode (accuracyPair x s) seed witness))
      (rawWitnessLength (accuracyPair x s))).card = schubert x := by
  let y := accuracyPair x s
  let R : Fin (rawSeedLength y) → Bool := fun i => seed.get (i.cast hseed.symm)
  have hR : List.ofFn R = seed :=
    (List.ofFn_congr hseed seed.get).symm.trans (List.ofFn_get seed)
  have h := raw_sandwich_pointwise y R
  dsimp only at h
  rw [hR, show wireCoefficient y = schubert x from wireCoefficient_accuracyPair x s] at h
  have hrev :
      acceptedBits (fun witness => rawUpper (verifierCode y seed witness)) (rawWitnessLength y) ⊆
        acceptedBits (fun witness => rawLower (verifierCode y seed witness))
          (rawWitnessLength y) := by
    intro w hw
    exact (mem_acceptedBits _ _ _).mpr
      (hno (List.ofFn w) List.length_ofFn ((mem_acceptedBits _ _ _).mp hw))
  have hlower := le_antisymm h.2.1 (h.2.2.trans (Finset.card_le_card hrev))
  have hsame := Finset.Subset.antisymm hrev h.1
  exact ⟨hlower, (congrArg Finset.card hsame).trans hlower⟩

/-- On either short branch, a correctly sized seed cannot have a discrepant witness. -/
theorem no_discrepancy_of_short (y seed witness : List Bool) (hy : ¬ NontrivialCode y)
    (hseed : seed.length = rawSeedLength y) (hwitness : witness.length = rawWitnessLength y)
    (hu : rawUpper (verifierCode y seed witness) = true) :
    rawLower (verifierCode y seed witness) = true := by
  by_cases hb : BalancedCode y
  · have hn : inputRank y = 1 := by
      have hp := hb.1.2.2
      have hr : ¬ 2 ≤ inputRank y := fun h => hy ⟨hb, h⟩
      omega
    exact (rawLower_rank_one y seed witness hb hn hseed hwitness).mpr
      ((rawUpper_rank_one y seed witness hb hn hseed hwitness).mp hu)
  · rw [rawUpper_reject_of_not_balanced y seed witness hb] at hu
    contradiction

end Sandwich
