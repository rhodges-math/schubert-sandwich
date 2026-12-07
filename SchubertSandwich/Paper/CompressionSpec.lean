import SchubertSandwich.Paper.SeedMapCircuit
import SchubertSandwich.Paper.OmittedSeedCounting
import SchubertSandwich.Paper.CommonWitnesses
import Mathlib.Data.Fintype.BigOperators

/-! # The accuracy-one seed projection -/

namespace Sandwich

open Complexity CubeCovers Permanents

attribute [local irreducible] discrepancyDecoder compressionContext compressionArity
  compressedSeedLength inputRank rawSeedLength rawWitnessLength rawLower rawUpper

private theorem compressionCircuit_projection (x short : List Bool)
    (hx : NontrivialCode (compressionContext x)) :
    compressionCircuit (pair x short) =
      seedMap (inputRank (compressionContext x)) short := by
  have hguard : NontrivialCode (compressionContext (pairFst (pair x short))) := by
    simpa only [pairFst_pair] using hx
  unfold compressionCircuit
  dsimp only
  rw [ite_eq_left hguard, pairFst_pair, pairSnd_pair]

private theorem seedMap_has_omitted {n : ℕ} (hpos : 0 < seedLength n 1) :
    ∃ seed : List Bool, seed.length = seedLength n 1 ∧
      ∀ short : List Bool, short.length = seedLength n 1 - 1 → seedMap n short ≠ seed := by
  classical
  let f (z : List.Vector Bool (seedLength n 1 - 1)) : List.Vector Bool (seedLength n 1) :=
    ⟨seedMap n z.val, seedMap_length n z.val⟩
  by_contra! h
  have hsurj : Function.Surjective f := by
    intro seed
    obtain ⟨short, hl, hs⟩ := h seed.val seed.property
    exact ⟨⟨short, hl⟩, Subtype.ext hs⟩
  have hcard := Fintype.card_le_of_surjective f hsurj
  simp only [card_vector, Fintype.card_bool] at hcard
  have hdouble : (2 : ℕ) ^ seedLength n 1 = 2 ^ (seedLength n 1 - 1) * 2 := by
    rw [← pow_succ]
    congr 1
    omega
  rw [hdouble] at hcard
  have hp : 0 < (2 : ℕ) ^ (seedLength n 1 - 1) := by positivity
  omega

/-- The rank-indexed decoder's seed projection is a uniform Boolean circuit.
It covers every seed with a discrepancy, and an omitted seed exists and gives exact counts. -/
theorem seedMap_spec :
    (∃ circuit : List Bool → ℕ → BooleanCircuit,
      (fun rank =>
        (List.range (seedLength rank.length 1)).flatMap
          fun i => delimit ((circuit rank i).cnf.encode)) ∈ FP ∧
      (∀ rank i, (circuit rank i).inputs = seedLength rank.length 1 - 1) ∧
      ∀ rank description, description.length = seedLength rank.length 1 - 1 →
        (List.range (seedLength rank.length 1)).map
          (fun i => (circuit rank i).eval description) = seedMap rank.length description) ∧
    ∀ x : List Bool, NontrivialCode (compressionContext x) →
      let n := inputRank (compressionContext x)
      let m := seedLength n 1 - 1
      (∀ short, short.length = m →
        seedMap n short = pairFst (discrepancyDecoder (descriptionCode n 1 short)) ∧
        (seedMap n short).length = seedLength n 1) ∧
      (∀ seed witness : List Bool, seed.length = seedLength n 1 →
        witness.length = rawWitnessLength (compressionContext x) →
        acceptUpper (compressionContext x) seed witness = true →
        acceptLower (compressionContext x) seed witness = false →
        ∃ short : List Bool, short.length = m ∧ seedMap n short = seed) ∧
      (∃ seed, seed.length = seedLength n 1 ∧
        ∀ short : List Bool, short.length = m → seedMap n short ≠ seed) ∧
      ∀ seed, seed.length = seedLength n 1 →
        (∀ short : List Bool, short.length = m → seedMap n short ≠ seed) →
        (binaryLowerWitnesses (compressionContext x) seed).card = schubert x ∧
        (binaryUpperWitnesses (compressionContext x) seed).card = schubert x := by
  refine ⟨seedMap_circuit, ?_⟩
  intro x hx
  let n := inputRank (compressionContext x)
  have hseed : rawSeedLength (compressionContext x) = seedLength n 1 := by
    rw [rawSeedLength_of_nontrivial hx, compressionContext_accuracy]
  have hsucc := (compressionArity_succ hx).trans hseed
  have harity : compressionArity x = seedLength n 1 - 1 := by omega
  have hpositive : 0 < seedLength n 1 := by omega
  refine ⟨fun short _ => ⟨rfl, seedMap_length n short⟩, ?_, seedMap_has_omitted hpositive, ?_⟩
  · intro seed witness hs hw hu hl
    obtain ⟨short, hshort, hvalue⟩ :=
      compressionCircuit_hits_bad_seed x seed witness hx (hs.trans hseed.symm) hw hu hl
    exact ⟨short, hshort.trans harity, (compressionCircuit_projection x short hx).symm.trans hvalue⟩
  · intro seed hs hmiss
    apply exact_counts_of_omitted_seed x seed hx (hs.trans hsucc.symm)
    intro short hshort
    rw [compressionCircuit_projection x short hx]
    exact hmiss short (hshort.trans harity)

end Sandwich
