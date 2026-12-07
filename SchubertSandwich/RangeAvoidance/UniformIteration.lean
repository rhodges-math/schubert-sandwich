import SchubertSandwich.RangeAvoidance.Iteration
import SchubertSandwich.Encodings.FixedFields

/-!
# Uniform polynomial-time iteration

A single bitstring program takes the input parameter together with the current word. Normalizing
its state prefix makes the iteration total, and its encoding grows by exactly one bit per round.
-/

namespace RangeAvoidance

open Complexity
open LinearProgramming

/-- The normalized transition of a uniform bitstring program at a fixed input parameter. -/
def uniformTransition (C : List Bool → List Bool) (m : List Bool → ℕ) (input : List Bool)
    (word : List.Vector Bool (m input)) : List.Vector Bool (m input) × Bool :=
  (⟨fitTo (m input) (C (pair input word.val)), length_fitTo _ _⟩,
    (C (pair input word.val))[m input]?.getD false)

/-- The fixed-width initial state decoded from a paired uniform input and source word. -/
def initialWord (m : List Bool → ℕ) (code : List Bool) : List.Vector Bool (m (pairFst code)) :=
  ⟨fitTo (m (pairFst code)) (pairSnd code), length_fitTo _ _⟩

/-- Encode the input parameter, normalized current state, and initially empty emitted-bit list. -/
def uniformIterationInitial (m : List Bool → ℕ) (code : List Bool) : List Bool :=
  pair (pairFst code) (pair (initialWord m code).val [])

/-- One uniform step keeps the parameter and prepends its new emitted bit. -/
def uniformIterationStep (C : List Bool → List Bool) (m : List Bool → ℕ)
    (code : List Bool) : List Bool :=
  let input := pairFst code
  let word := pairFst (pairSnd code)
  let bits := pairSnd (pairSnd code)
  let output := C (pair input word)
  pair input (pair (fitTo (m input) output) (output[m input]?.getD false :: bits))

/-- Serialize the final state followed by all emitted bits in reverse chronological order. -/
def uniformIteratedMap (C : List Bool → List Bool) (m : List Bool → ℕ)
    (code : List Bool) : List Bool :=
  let result := (uniformIterationStep C m)^[m (pairFst code)] (uniformIterationInitial m code)
  pairFst (pairSnd result) ++ pairSnd (pairSnd result)

/-- The encoded uniform loop agrees with iteration of the normalized finite-state transition. -/
theorem uniformIteration_state (C : List Bool → List Bool) (m : List Bool → ℕ)
    (code : List Bool) (rounds : ℕ) :
    (uniformIterationStep C m)^[rounds] (uniformIterationInitial m code) =
      let result := iterateData (uniformTransition C m (pairFst code)) (initialWord m code) rounds
      pair (pairFst code) (pair result.1.val result.2) := by
  induction rounds with
  | zero => rfl
  | succ rounds ih =>
      rw [Function.iterate_succ_apply', ih, iterateData_succ]
      simp only [uniformIterationStep, pairFst_pair, pairSnd_pair, iterationStep,
        uniformTransition]

/-- Every encoded round increases the state length by precisely one bit. -/
theorem uniformIteration_length (C : List Bool → List Bool) (m : List Bool → ℕ)
    (code : List Bool) (rounds : ℕ) :
    ((uniformIterationStep C m)^[rounds] (uniformIterationInitial m code)).length =
      2 * (pairFst code).length + 2 * m (pairFst code) + rounds + 4 := by
  rw [uniformIteration_state]
  dsimp only
  have hwidth : ((iterateData (uniformTransition C m (pairFst code))
      (initialWord m code) rounds).1.val).length = m (pairFst code) :=
    List.Vector.toList_length _
  rw [pair_length, pair_length, hwidth, iterateData_length]
  omega

/-- Initializing the encoded loop is uniform polynomial-time. -/
theorem uniformIterationInitial_mem_FP {m : List Bool → ℕ} (hm : UnaryFn m) :
    uniformIterationInitial m ∈ FP :=
  mem_FP_pair pairFst_mem_FP (mem_FP_pair
    (fitTo_mem_FP (hm.comp pairFst_mem_FP) pairSnd_mem_FP) (constFn_mem_FP []))

/-- A uniform expanding-map program gives a polynomial-time encoded iteration step. -/
theorem uniformIterationStep_mem_FP {C : List Bool → List Bool} {m : List Bool → ℕ}
    (hC : C ∈ FP) (hm : UnaryFn m) : uniformIterationStep C m ∈ FP := by
  have hword := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  have hbits := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  have houtput := mem_FP_comp (mem_FP_pair pairFst_mem_FP hword) hC
  have hwidth := hm.comp pairFst_mem_FP
  exact mem_FP_pair pairFst_mem_FP (mem_FP_pair
    (fitTo_mem_FP hwidth houtput)
    (Cobham.appendFn_mem_FP (getBit_mem_FP houtput hwidth) hbits))

/-- The entire m-round iterated map is uniform polynomial-time on every bitstring input. -/
theorem uniformIteratedMap_mem_FP {C : List Bool → List Bool} {m : List Bool → ℕ}
    (hC : C ∈ FP) (hm : UnaryFn m) : uniformIteratedMap C m ∈ FP := by
  have hloop := iterate_mem_FP_of_step_le (uniformIterationStep_mem_FP hC hm)
    (uniformIterationInitial_mem_FP hm) (hm.comp pairFst_mem_FP).mem_FP 1 (by
      intro code rounds _
      rw [uniformIteration_length, uniformIteration_length]
      omega)
  have hstate := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  have hbits := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  apply mem_FP_of_eq (mem_FP_comp hloop (Cobham.appendFn_mem_FP hstate hbits))
  intro code
  simp only [Function.comp_apply, List.length_replicate]
  rfl

/-- The two serialized output blocks always have the prescribed total length. -/
theorem uniformIteratedMap_length (C : List Bool → List Bool) (m : List Bool → ℕ)
    (code : List Bool) : (uniformIteratedMap C m code).length = 2 * m (pairFst code) := by
  unfold uniformIteratedMap
  rw [uniformIteration_state]
  simp only [pairFst_pair, pairSnd_pair, List.length_append]
  have hwidth : ((iterateData (uniformTransition C m (pairFst code))
      (initialWord m code) (m (pairFst code))).1.val).length = m (pairFst code) :=
    List.Vector.toList_length _
  rw [hwidth, iterateData_length]
  omega

end RangeAvoidance
