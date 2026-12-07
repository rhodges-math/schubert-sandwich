import SchubertSandwich.Paper.RawEventSemantics
import SchubertSandwich.Paper.BitSampling
import SchubertSandwich.Paper.CommonWitnesses

/-! # The polynomial-time binary predicates on the prescribed grid -/

namespace Sandwich

open Complexity LinearProgramming CubeCovers

attribute [local irreducible] rawLower rawUpper sourceCenterCoefficientData sourceIndexOfBits
  targetIndexOfBits slotOfWitnessBits inputDimension inputAccuracy

/-- The binary predicates test exactly membership of the decoded geometric witness. -/
theorem binaryWitnessTests (input seed : List Bool) (bits : Fin (rawWitnessLength input) → Bool)
    (hseed : seed.length = rawSeedLength input) (hinput : NontrivialCode input) :
    let n := inputRank input
    let s := inputAccuracy input
    let witness := List.ofFn bits
    let t := fun i => (targetCenter n s (targetIndexOfBits n s seed) i : ℝ)
    let Q := sourceIndexOfBits n s witness
    let j := slotOfWitnessBits n s witness
    let coeffs := sourceCenterCoefficientData (inputTriple input) s
    (acceptLower input seed witness = true ↔ bits ∈ binaryLowerWitnesses input seed) ∧
    (bits ∈ binaryLowerWitnesses input seed ↔
      ∃ hj : j < coefficientCap n, (Q, ⟨j, hj⟩) ∈ lowerWitnesses coeffs t) ∧
    (acceptUpper input seed witness = true ↔ bits ∈ binaryUpperWitnesses input seed) ∧
    (bits ∈ binaryUpperWitnesses input seed ↔
      ∃ hj : j < coefficientCap n, (Q, ⟨j, hj⟩) ∈ upperWitnesses coeffs t) := by
  intro n s witness t Q j coeffs
  let z := verifierCode input seed witness
  have hdata : verifierData z = input := verifierInput_verifierCode _ _ _
  have hy : NontrivialCode (verifierData z) := by rw [hdata]; exact hinput
  have hz : ValidVerifier z := validVerifier_code _ _ _ hseed List.length_ofFn
  have hseed' : verifierSeed z = seed := verifierSeed_verifierCode _ _ _
  have hwitness' : verifierWitness z = witness := verifierWitness_verifierCode _ _ _
  let event (upper : Bool) (y R W : List Bool) : Prop :=
    let m := inputRank y
    let a := inputAccuracy y
    let point := fun i => (targetCenter m a (targetIndexOfBits m a R) i : ℝ)
    let coefficients := sourceCenterCoefficientData (inputTriple y) a
    ∃ hslot : slotOfWitnessBits m a W < coefficientCap m,
      let pair : CoverWitness m a := (sourceIndexOfBits m a W, ⟨slotOfWitnessBits m a W, hslot⟩)
      point ∈ (if upper then upperEvent coefficients pair else lowerEvent coefficients pair)
  have hlower := rawLower_event_iff z hz hy
  have hupper := rawUpper_event_iff z hz hy
  change rawLower z = true ↔ event false (verifierData z) (verifierSeed z) (verifierWitness z)
    at hlower
  change rawUpper z = true ↔ event true (verifierData z) (verifierSeed z) (verifierWitness z)
    at hupper
  rw [hdata, hseed', hwitness'] at hlower hupper
  have hlo : bits ∈ binaryLowerWitnesses input seed ↔ acceptLower input seed witness = true :=
    mem_acceptedBits _ _ _
  have hup : bits ∈ binaryUpperWitnesses input seed ↔ acceptUpper input seed witness = true :=
    mem_acceptedBits _ _ _
  exact ⟨hlo.symm, hlo.trans (hlower.trans
    (exists_congr fun hj => (mem_lowerWitnesses coeffs t (Q, ⟨j, hj⟩)).symm)),
    hup.symm, hup.trans (hupper.trans
      (exists_congr fun hj => (mem_upperWitnesses coeffs t (Q, ⟨j, hj⟩)).symm))⟩

/-- Both witness predicates run in polynomial time and have the same computable lengths. -/
theorem binaryPredicates_spec :
    {code | acceptLower
      (pairFst (pairFst code)) (pairSnd (pairFst code)) (pairSnd code) = true} ∈ P ∧
    {code | acceptUpper
      (pairFst (pairFst code)) (pairSnd (pairFst code)) (pairSnd code) = true} ∈ P ∧
    UnaryFn rawSeedLength ∧ UnaryFn rawWitnessLength ∧
    ∀ (input seed : List Bool) (bits : Fin (rawWitnessLength input) → Bool),
      seed.length = rawSeedLength input → NontrivialCode input →
      let n := inputRank input
      let s := inputAccuracy input
      let witness := List.ofFn bits
      let t := fun i => (targetCenter n s (targetIndexOfBits n s seed) i : ℝ)
      let Q := sourceIndexOfBits n s witness
      let j := slotOfWitnessBits n s witness
      let coeffs := sourceCenterCoefficientData (inputTriple input) s
      (bits ∈ binaryLowerWitnesses input seed ↔
        ∃ hj : j < coefficientCap n, (Q, ⟨j, hj⟩) ∈ lowerWitnesses coeffs t) ∧
      (bits ∈ binaryUpperWitnesses input seed ↔
        ∃ hj : j < coefficientCap n, (Q, ⟨j, hj⟩) ∈ upperWitnesses coeffs t) := by
  refine ⟨acceptLower_mem_P, acceptUpper_mem_P, rawSeedLength_unary, rawWitnessLength_unary, ?_⟩
  intro input seed bits hseed hinput
  have h := binaryWitnessTests input seed bits hseed hinput
  exact ⟨h.2.1, h.2.2.2⟩

end Sandwich
