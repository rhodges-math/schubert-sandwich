import SchubertSandwich.Paper.CompressionRange
import SchubertSandwich.Paper.RawBoundaryCounts
import SchubertSandwich.CubeCovers.DecoderCount

/-! # Mean discrepancy from uniform descriptions

Every discrepant seed-witness pair has a description in the same shorter Boolean cube.
Counting the decoder's range gives the mean bound. The short input branches have equal
lower and upper witness sets.
-/

namespace Sandwich

open Complexity CubeCovers

attribute [local irreducible] rawLower rawUpper inputRank inputDimension

/-- Uniform pair descriptions bound the mean discrepancy on every raw input. -/
theorem raw_gap_average_le (y : List Bool) :
    let L := fun seed : Fin (rawSeedLength y) → Bool =>
      acceptedBits (fun bits => rawLower (verifierCode y (List.ofFn seed) bits))
        (rawWitnessLength y)
    let U := fun seed : Fin (rawSeedLength y) → Bool =>
      acceptedBits (fun bits => rawUpper (verifierCode y (List.ofFn seed) bits))
        (rawWitnessLength y)
    (∑ seed, (((U seed) \ (L seed)).card : ℝ)) / (2 : ℝ) ^ rawSeedLength y ≤
      ((2 : ℝ) ^ inputAccuracy y)⁻¹ := by
  classical
  dsimp only
  by_cases hy : NontrivialCode y
  · let n := inputRank y
    let s := inputAccuracy y
    let descriptionBits := seedLength n s - s
    let gap := fun seed : Fin (rawSeedLength y) → Bool =>
      acceptedBits (fun bits => rawUpper (verifierCode y (List.ofFn seed) bits))
          (rawWitnessLength y) \
        acceptedBits (fun bits => rawLower (verifierCode y (List.ofFn seed) bits))
          (rawWitnessLength y)
    let decode := fun bits : Fin descriptionBits → Bool =>
      let output := discrepancyDecoder (descriptionCode n s (List.ofFn bits))
      ((fun i : Fin (rawSeedLength y) => (pairFst output).getD i.val false),
        (fun i : Fin (rawWitnessLength y) => (pairSnd output).getD i.val false))
    have covers (seed : Fin (rawSeedLength y) → Bool)
        (witness : Fin (rawWitnessLength y) → Bool) (hw : witness ∈ gap seed) :
        ∃ bits, decode bits = (seed, witness) := by
      obtain ⟨hu, hl⟩ := Finset.mem_sdiff.mp hw
      have hupper := (mem_acceptedBits _ _ _).mp hu
      have hnotLower : rawLower (verifierCode y (List.ofFn seed) (List.ofFn witness)) ≠ true :=
        fun h => hl ((mem_acceptedBits _ _ _).mpr h)
      have hlower : rawLower (verifierCode y (List.ofFn seed) (List.ofFn witness)) = false := by
        cases h : rawLower (verifierCode y (List.ofFn seed) (List.ofFn witness))
        · rfl
        · exact False.elim (hnotLower h)
      have hz := validVerifier_code y (List.ofFn seed) (List.ofFn witness)
        List.length_ofFn List.length_ofFn
      have hmain : NontrivialCode (verifierData
          (verifierCode y (List.ofFn seed) (List.ofFn witness))) := by
        simpa only [verifierInput_verifierCode] using hy
      obtain ⟨description, hlength, hdecode⟩ :=
        discrepancyDecoder_hits_exact _ hz hmain hupper hlower
      simp only [verifierInput_verifierCode, verifierSeed_verifierCode,
        verifierWitness_verifierCode] at hlength hdecode
      change discrepancyDecoder (descriptionCode n s description) =
        pair (List.ofFn seed) (List.ofFn witness) at hdecode
      let bits : Fin descriptionBits → Bool := fun i => description.get (i.cast hlength.symm)
      have hbits : List.ofFn bits = description :=
        (List.ofFn_congr hlength description.get).symm.trans (List.ofFn_get description)
      refine ⟨bits, ?_⟩
      apply Prod.ext <;> funext i
      · simp only [decode, hbits, hdecode, pairFst_pair, List.getD_eq_getElem?_getD,
          List.getElem?_ofFn, i.isLt, dite_true, Option.getD_some]
      · simp only [decode, hbits, hdecode, pairSnd_pair, List.getD_eq_getElem?_getD,
          List.getElem?_ofFn, i.isLt, dite_true, Option.getD_some]
    apply gap_average_le_of_decoder gap decode covers
    rw [rawSeedLength_of_nontrivial hy]
    have hsaving := shortSeedBits_saving (n := n) (by have := hy.2; omega) s
    change seedLength n s - s + s ≤ seedLength n s
    omega
  · have hequal (seed : Fin (rawSeedLength y) → Bool) :
        acceptedBits (fun bits => rawUpper (verifierCode y (List.ofFn seed) bits))
            (rawWitnessLength y) =
          acceptedBits (fun bits => rawLower (verifierCode y (List.ofFn seed) bits))
            (rawWitnessLength y) := by
      by_cases hb : BalancedCode y
      · have hn : inputRank y = 1 := by
          have hp := hb.1.2.2
          have hsmall : ¬ 2 ≤ inputRank y := fun h => hy ⟨hb, h⟩
          omega
        rw [acceptedUpper_rank_one y hb hn seed, acceptedLower_rank_one y hb hn seed]
      · rw [acceptedUpper_of_not_balanced y (List.ofFn seed) hb,
          acceptedLower_of_not_balanced y (List.ofFn seed) hb]
    simp only [hequal, Finset.sdiff_self, Finset.card_empty, Nat.cast_zero,
      Finset.sum_const_zero, zero_div]
    positivity

end Sandwich
