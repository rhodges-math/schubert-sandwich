import SchubertSandwich.Paper.RawPredicateFP
import SchubertSandwich.Paper.CountingVerifier

/-! # Binary predicates and their common witness sets -/

noncomputable section

namespace Sandwich

open Complexity CubeCovers

/-- The lower acceptance predicate on an input, seed and witness. -/
def acceptLower (input seed witness : List Bool) : Bool :=
  rawLower (verifierCode input seed witness)

/-- The upper acceptance predicate on an input, seed and witness. -/
def acceptUpper (input seed witness : List Bool) : Bool :=
  rawUpper (verifierCode input seed witness)

/-- The lower test on paired inputs is a polynomial-time language. -/
theorem acceptLower_mem_P :
    {code | acceptLower (pairFst (pairFst code)) (pairSnd (pairFst code)) (pairSnd code) =
      true} ∈ P :=
  countingVerifier_mem_P rawLower_mem_FP

/-- The upper test on paired inputs is a polynomial-time language. -/
theorem acceptUpper_mem_P :
    {code | acceptUpper (pairFst (pairFst code)) (pairSnd (pairFst code)) (pairSnd code) =
      true} ∈ P :=
  countingVerifier_mem_P rawUpper_mem_FP

/-- The accepted binary witnesses of the prescribed length for the lower test. -/
def binaryLowerWitnesses (input seed : List Bool) : Finset (Fin (rawWitnessLength input) → Bool) :=
  acceptedBits (acceptLower input seed) (rawWitnessLength input)

/-- The accepted binary witnesses of the prescribed length for the upper test. -/
def binaryUpperWitnesses (input seed : List Bool) : Finset (Fin (rawWitnessLength input) → Bool) :=
  acceptedBits (acceptUpper input seed) (rawWitnessLength input)

end Sandwich
