import SchubertSandwich.Paper.RawPredicates
import SchubertSandwich.CubeCovers.BitCounts
import SchubertSandwich.SchubertIntersections.SmallRanks
import SchubertSandwich.Paper.SchubertInput

/-! # Exact verifier counts outside the main rank branch

Malformed and degree-incompatible inputs accept no witnesses. In rank one the
same verifiers recognize precisely the single full all-false witness.
-/

noncomputable section

namespace Sandwich

open CubeCovers RelativizedClasses

/-- The coefficient of a verifier input, with value zero on malformed inputs. -/
def wireCoefficient (y : List Bool) : ℕ := by
  classical
  exact if ValidCode y then decodedCoefficient (inputTriple y) else 0

/-- A valid verifier input has the coefficient of its decoded permutation triple. -/
theorem wireCoefficient_of_valid {y : List Bool} (hy : ValidCode y) :
    wireCoefficient y = SchubertIntersections.schubertCoefficient
      (inputPermutation 0 (inputTriple y) hy.2.1)
      (inputPermutation 1 (inputTriple y) hy.2.1)
      (inputPermutation 2 (inputTriple y) hy.2.1) := by
  unfold wireCoefficient decodedCoefficient
  rw [ite_eq_left hy]
  exact dite_eq_left hy.2.1

/-- A malformed verifier input has coefficient zero. -/
theorem wireCoefficient_of_invalid {y : List Bool} (hy : ¬ ValidCode y) :
    wireCoefficient y = 0 := by
  unfold wireCoefficient
  exact ite_eq_right hy

/-- The verifier's coefficient on an accuracy pair is the external Schubert function. -/
theorem wireCoefficient_accuracyPair (x : List Bool) (s : ℕ) :
    wireCoefficient (accuracyPair x s) = schubert x := by
  by_cases h : Encodings.PaperTripleValid x
  · unfold wireCoefficient
    rw [ite_eq_left ((validCode_accuracyPair_iff x s).mpr h), inputTriple_accuracyPair]
    rfl
  · rw [wireCoefficient_of_invalid (fun hp => h ((validCode_accuracyPair_iff x s).mp hp)),
      schubert_of_invalid h]

/-- Every lower output on a nonbalanced input rejects, independently of the two fields. -/
theorem rawLower_reject_of_not_balanced (y seed witness : List Bool)
    (hy : ¬BalancedCode y) : rawLower (verifierCode y seed witness) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact hy (by simpa only [verifierInput_verifierCode] using
    ((rawLower_eq_true _).mp h).2.1)

/-- Every upper output on a nonbalanced input rejects on the identical wire format. -/
theorem rawUpper_reject_of_not_balanced (y seed witness : List Bool)
    (hy : ¬BalancedCode y) : rawUpper (verifierCode y seed witness) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact hy (by simpa only [verifierInput_verifierCode] using
    ((rawUpper_eq_true _).mp h).2.1)

/-- A nonbalanced raw input has no accepted lower witnesses at its prescribed length. -/
theorem acceptedLower_of_not_balanced (y seed : List Bool) (hy : ¬BalancedCode y) :
    acceptedBits (fun bits => rawLower (verifierCode y seed bits)) (rawWitnessLength y) = ∅ := by
  ext bits
  simp only [mem_acceptedBits, rawLower_reject_of_not_balanced y seed (List.ofFn bits) hy,
    Bool.false_eq_true]
  simp

/-- A nonbalanced raw input has no accepted upper witnesses either. -/
theorem acceptedUpper_of_not_balanced (y seed : List Bool) (hy : ¬BalancedCode y) :
    acceptedBits (fun bits => rawUpper (verifierCode y seed bits)) (rawWitnessLength y) = ∅ := by
  ext bits
  simp only [mem_acceptedBits, rawUpper_reject_of_not_balanced y seed (List.ofFn bits) hy,
    Bool.false_eq_true]
  simp

/-- Both prescribed witness counts vanish on every nonbalanced raw input and every seed. -/
theorem rawCounts_of_not_balanced (y seed : List Bool) (hy : ¬BalancedCode y) :
    (acceptedBits (fun bits => rawLower (verifierCode y seed bits)) (rawWitnessLength y)).card = 0 ∧
      (acceptedBits (fun bits => rawUpper (verifierCode y seed bits))
        (rawWitnessLength y)).card = 0 := by
  rw [acceptedLower_of_not_balanced y seed hy, acceptedUpper_of_not_balanced y seed hy]
  exact ⟨rfl, rfl⟩

/-- At rank one the lower predicate recognizes the full canonical witness exactly. -/
theorem rawLower_rank_one (y seed witness : List Bool) (hy : BalancedCode y)
    (hn : inputRank y = 1) (hseed : seed.length = rawSeedLength y)
    (hwitness : witness.length = rawWitnessLength y) :
    rawLower (verifierCode y seed witness) = true ↔
      witness = List.replicate (rawWitnessLength y) false := by
  rw [rawLower_eq_true]
  unfold rawLowerAccept
  simp only [verifierInput_verifierCode]
  have hvalid := validVerifier_code y seed witness hseed hwitness
  simp only [hvalid, hy, hn, true_and, show ¬(2 ≤ 1) by decide, false_and, or_false,
    CanonicalWitness, verifierInput_verifierCode, verifierWitness_verifierCode]

/-- The upper predicate has the same rank-one single-witness behavior. -/
theorem rawUpper_rank_one (y seed witness : List Bool) (hy : BalancedCode y)
    (hn : inputRank y = 1) (hseed : seed.length = rawSeedLength y)
    (hwitness : witness.length = rawWitnessLength y) :
    rawUpper (verifierCode y seed witness) = true ↔
      witness = List.replicate (rawWitnessLength y) false := by
  rw [rawUpper_eq_true]
  unfold rawUpperAccept
  simp only [verifierInput_verifierCode]
  have hvalid := validVerifier_code y seed witness hseed hwitness
  simp only [hvalid, hy, hn, true_and, show ¬(2 ≤ 1) by decide, false_and, or_false,
    CanonicalWitness, verifierInput_verifierCode, verifierWitness_verifierCode]

/-- Both verifiers reject strings of either incorrect field length. -/
theorem raw_reject_wrong_length (y seed witness : List Bool)
    (h : seed.length ≠ rawSeedLength y ∨ witness.length ≠ rawWitnessLength y) :
    rawLower (verifierCode y seed witness) = false ∧
      rawUpper (verifierCode y seed witness) = false := by
  have hbad : ¬ ValidVerifier (verifierCode y seed witness) := by
    intro hv
    have hseed : seed.length = rawSeedLength y := by
      simpa only [verifierSeed_verifierCode, verifierInput_verifierCode] using hv.2.1
    have hwitness : witness.length = rawWitnessLength y := by
      simpa only [verifierWitness_verifierCode, verifierInput_verifierCode] using hv.2.2
    exact h.elim (fun hn => hn hseed) (fun hn => hn hwitness)
  exact ⟨Bool.eq_false_iff.mpr (fun hL => hbad ((rawLower_eq_true _).mp hL).1),
    Bool.eq_false_iff.mpr (fun hU => hbad ((rawUpper_eq_true _).mp hU).1)⟩

/-- Both verifiers reject any slot at or above the coefficient cap in the geometric branch. -/
theorem raw_reject_slot (y seed witness : List Bool) (hn : 2 ≤ inputRank y)
    (hslot : coefficientCap (inputRank y) ≤
      slotOfWitnessBits (inputRank y) (inputAccuracy y) witness) :
    rawLower (verifierCode y seed witness) = false ∧
      rawUpper (verifierCode y seed witness) = false := by
  have hupper : ¬rawUpperAccept (verifierCode y seed witness) := by
    intro h
    rcases h.2.2 with ⟨hone, _⟩ | ⟨_, hlower, _⟩
    · rw [verifierInput_verifierCode] at hone
      omega
    · simp only [verifierInput_verifierCode, verifierWitness_verifierCode] at hlower
      exact (not_lt_of_ge hslot) hlower
  exact ⟨Bool.eq_false_iff.mpr (fun hL =>
    hupper (rawLowerAccept_implies_upper _ ((rawLower_eq_true _).mp hL))),
    Bool.eq_false_iff.mpr (fun hU => hupper ((rawUpper_eq_true _).mp hU))⟩

/-- For a valid rank-one input, the empty seed and the one-bit zero witness are accepted. -/
theorem raw_rank_one_exact (y : List Bool) (hy : ValidCode y) (hn : inputRank y = 1) :
    rawSeedLength y = 0 ∧ rawWitnessLength y = 1 ∧
    ∀ seed witness : List Bool,
      (rawLower (verifierCode y seed witness) = true ↔ seed = [] ∧ witness = [false]) ∧
      (rawUpper (verifierCode y seed witness) = true ↔ seed = [] ∧ witness = [false]) := by
  have hb : BalancedCode y := by
    refine ⟨hy, (inputIsBalanced_iff _ hy.2.1).mpr ?_⟩
    have : Subsingleton (Fin (inputDimension (inputTriple y))) := by
      change Subsingleton (Fin (inputRank y))
      rw [hn]
      infer_instance
    have hlen (i : Fin 3) :
        Schubert.FinPermutation.length (inputPermutation i (inputTriple y) hy.2.1) = 0 := by
      have hp : inputPermutation i (inputTriple y) hy.2.1 = Equiv.refl (Fin (inputRank y)) :=
        Subsingleton.elim _ _
      rw [hp]
      exact Schubert.FinPermutation.length_refl _
    rw [hlen 0, hlen 1, hlen 2]
  have hshort := rawLengths_of_not_nontrivial (y := y) (fun h => by have := h.2; omega)
  refine ⟨hshort.1, hshort.2, fun seed witness => ?_⟩
  by_cases hseed : seed.length = rawSeedLength y
  · by_cases hwitness : witness.length = rawWitnessLength y
    · have hs : seed = [] := List.length_eq_zero_iff.mp (hseed.trans hshort.1)
      rw [rawLower_rank_one y seed witness hb hn hseed hwitness,
        rawUpper_rank_one y seed witness hb hn hseed hwitness, hshort.2]
      simp only [hs, true_and, List.replicate_succ, List.replicate_zero]
    · obtain ⟨hL, hU⟩ := raw_reject_wrong_length y seed witness (Or.inr hwitness)
      have hw : witness ≠ [false] := fun he => hwitness (by simp [he, hshort.2])
      simp [hL, hU, hw]
  · obtain ⟨hL, hU⟩ := raw_reject_wrong_length y seed witness (Or.inl hseed)
    have hs : seed ≠ [] := fun he => hseed (by simp [he, hshort.1])
    simp [hL, hU, hs]

/-- Malformed and unbalanced inputs have the short format and both reject every witness. -/
theorem raw_rejection_exact (y : List Bool) (hy : ¬ BalancedCode y) :
    rawSeedLength y = 0 ∧ rawWitnessLength y = 1 ∧
      ∀ seed witness : List Bool,
        rawLower (verifierCode y seed witness) = false ∧
        rawUpper (verifierCode y seed witness) = false := by
  have hshort := rawLengths_of_not_nontrivial (y := y) (hy ∘ And.left)
  exact ⟨hshort.1, hshort.2, fun seed witness =>
    ⟨rawLower_reject_of_not_balanced y seed witness hy,
      rawUpper_reject_of_not_balanced y seed witness hy⟩⟩

/-- Rank-one lower acceptance is exactly the singleton all-false binary witness. -/
theorem acceptedLower_rank_one (y : List Bool) (hy : BalancedCode y)
    (hn : inputRank y = 1) (seed : Fin (rawSeedLength y) → Bool) :
    acceptedBits (fun bits => rawLower (verifierCode y (List.ofFn seed) bits))
      (rawWitnessLength y) = {fun _ => false} := by
  ext bits
  rw [mem_acceptedBits, rawLower_rank_one y (List.ofFn seed) (List.ofFn bits) hy hn
    (by simp only [List.length_ofFn]) (by simp only [List.length_ofFn])]
  rw [← List.ofFn_const (rawWitnessLength y) false, List.ofFn_inj, Finset.mem_singleton]

/-- Rank-one upper acceptance is the identical singleton for every full-length seed. -/
theorem acceptedUpper_rank_one (y : List Bool) (hy : BalancedCode y)
    (hn : inputRank y = 1) (seed : Fin (rawSeedLength y) → Bool) :
    acceptedBits (fun bits => rawUpper (verifierCode y (List.ofFn seed) bits))
      (rawWitnessLength y) = {fun _ => false} := by
  ext bits
  rw [mem_acceptedBits, rawUpper_rank_one y (List.ofFn seed) (List.ofFn bits) hy hn
    (by simp only [List.length_ofFn]) (by simp only [List.length_ofFn])]
  rw [← List.ofFn_const (rawWitnessLength y) false, List.ofFn_inj, Finset.mem_singleton]

/-- Both rank-one witness counts equal one at every full-length seed. -/
theorem rawCounts_rank_one (y : List Bool) (hy : BalancedCode y)
    (hn : inputRank y = 1) (seed : Fin (rawSeedLength y) → Bool) :
    (acceptedBits (fun bits => rawLower (verifierCode y (List.ofFn seed) bits))
      (rawWitnessLength y)).card = 1 ∧
    (acceptedBits (fun bits => rawUpper (verifierCode y (List.ofFn seed) bits))
      (rawWitnessLength y)).card = 1 := by
  rw [acceptedLower_rank_one y hy hn seed, acceptedUpper_rank_one y hy hn seed]
  exact ⟨Finset.card_singleton _, Finset.card_singleton _⟩

/-- A valid off-degree input has genuine Schubert coefficient zero. -/
theorem inputCoefficient_of_not_balanced (y : List Bool) (hy : ValidCode y)
    (hb : ¬BalancedCode y) :
    SchubertIntersections.schubertCoefficient
      (inputPermutation 0 (inputTriple y) hy.2.1)
      (inputPermutation 1 (inputTriple y) hy.2.1)
      (inputPermutation 2 (inputTriple y) hy.2.1) = 0 := by
  apply SchubertIntersections.schubertCoefficient_of_not_balanced
  exact fun h => hb ⟨hy, (inputIsBalanced_iff (inputTriple y) hy.2.1).mpr h⟩

/-- Every valid parsed rank-one coefficient is the genuine coefficient one. -/
theorem inputCoefficient_rank_one (y : List Bool) (hy : ValidCode y) (hn : inputRank y = 1) :
    SchubertIntersections.schubertCoefficient
      (inputPermutation 0 (inputTriple y) hy.2.1)
      (inputPermutation 1 (inputTriple y) hy.2.1)
      (inputPermutation 2 (inputTriple y) hy.2.1) = 1 := by
  apply SchubertIntersections.schubertCoefficient_of_rank_le_one
  change inputRank y ≤ 1
  omega

/-- The lower and upper binary counts both equal the genuine coefficient in rank one. -/
theorem rawCounts_rank_one_coefficient (y : List Bool) (hy : BalancedCode y)
    (hn : inputRank y = 1) (seed : Fin (rawSeedLength y) → Bool) :
    let c := SchubertIntersections.schubertCoefficient
      (inputPermutation 0 (inputTriple y) hy.1.2.1)
      (inputPermutation 1 (inputTriple y) hy.1.2.1)
      (inputPermutation 2 (inputTriple y) hy.1.2.1)
    (acceptedBits (fun bits => rawLower (verifierCode y (List.ofFn seed) bits))
      (rawWitnessLength y)).card = c ∧
    (acceptedBits (fun bits => rawUpper (verifierCode y (List.ofFn seed) bits))
      (rawWitnessLength y)).card = c := by
  dsimp only
  rw [inputCoefficient_rank_one y hy.1 hn]
  exact rawCounts_rank_one y hy hn seed

/-- Both binary counts equal the zero genuine coefficient on a valid off-degree input. -/
theorem rawCounts_off_degree_coefficient (y seed : List Bool) (hy : ValidCode y)
    (hb : ¬BalancedCode y) :
    let c := SchubertIntersections.schubertCoefficient
      (inputPermutation 0 (inputTriple y) hy.2.1)
      (inputPermutation 1 (inputTriple y) hy.2.1)
      (inputPermutation 2 (inputTriple y) hy.2.1)
    (acceptedBits (fun bits => rawLower (verifierCode y seed bits)) (rawWitnessLength y)).card = c ∧
      (acceptedBits (fun bits => rawUpper (verifierCode y seed bits))
        (rawWitnessLength y)).card = c := by
  dsimp only
  rw [inputCoefficient_of_not_balanced y hy hb]
  exact rawCounts_of_not_balanced y seed hb

end Sandwich
