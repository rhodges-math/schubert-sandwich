import SchubertSandwich.Paper.InputIncidenceData

/-!
# Bounds for the internally computed factor stream

Every factor in the computed stream selects an matrix block and source
coordinates. The statements include empty canonical words and do not assume positive rank.
-/

noncomputable section

namespace Sandwich

open Encodings CompactIncidence

attribute [local irreducible] inputWords inputWordLength inputWordLabel inputOccurrenceCount
  inputDimension firstWordQuery tailOccurrenceOffset

/-- The adjointed tail occupies its assigned occurrence interval. -/
theorem tailOccurrenceOffset_add_length_le (third : Bool) (z : List Bool) :
    tailOccurrenceOffset third z + inputWordLength (tailWord third) z ≤
      inputOccurrenceCount z := by
  cases third <;> simp only [tailOccurrenceOffset, tailWord, Bool.false_eq_true,
    ite_false, ite_true, inputOccurrenceCount] <;> omega

/-- The reverse query is in the first word on the final stream interval. -/
theorem firstWordQuery_lt (third : Bool) (z : List Bool) {k : ℕ}
    (hk : k < factorStreamLength third z)
    (hstart : inputWordLength (tailWord third) z + inputDimension z ≤ k) :
    firstWordQuery third z k < inputWordLength 0 z := by
  unfold firstWordQuery factorStreamLength at *
  omega

/-- A terminal-phase stream position selects a genuine diagonal coordinate. -/
theorem streamActive_lt_phase (third : Bool) (z : List Bool) {k : ℕ}
    (hphase : streamIsPhase third z k = true) :
    streamActive third z k < inputDimension z := by
  have hp : inputWordLength (tailWord third) z ≤ k ∧
      k < inputWordLength (tailWord third) z + inputDimension z := of_decide_eq_true hphase
  rw [streamActive, ite_eq_right (by omega), ite_eq_left hp.2]
  omega

/-- A rotation stream position selects a genuine adjacent matrix block. -/
theorem streamActive_lt_polar (third : Bool) (z : List Bool)
    (h : ValidPermutationTriple z) {k : ℕ} (hk : k < factorStreamLength third z)
    (hphase : streamIsPhase third z k = false) :
    streamActive third z k < inputDimension z - 1 := by
  have hp : ¬ (inputWordLength (tailWord third) z ≤ k ∧
      k < inputWordLength (tailWord third) z + inputDimension z) := of_decide_eq_false hphase
  unfold streamActive
  split_ifs with htail hmiddle
  · exact inputWordLabel_lt (tailWord third) _ z h htail
  · exact (hp ⟨by omega, hmiddle⟩).elim
  · exact inputWordLabel_lt 0 _ z h (firstWordQuery_lt third z hk (by omega))

/-- A rotation radius lies among the rotation occurrences. -/
theorem streamRadial_lt_occurrence (third : Bool) (z : List Bool) {k : ℕ}
    (hk : k < factorStreamLength third z)
    (hphase : streamIsPhase third z k = false) :
    streamRadial third z k < inputOccurrenceCount z := by
  have hp : ¬ (inputWordLength (tailWord third) z ≤ k ∧
      k < inputWordLength (tailWord third) z + inputDimension z) := of_decide_eq_false hphase
  unfold streamRadial
  split_ifs with htail hmiddle
  · have hoffset := tailOccurrenceOffset_add_length_le third z
    omega
  · exact (hp ⟨by omega, hmiddle⟩).elim
  · have hquery := firstWordQuery_lt third z hk (by omega)
    unfold inputOccurrenceCount
    omega

/-- The angular coordinate of a rotation is its occurrence shifted by one radius block. -/
theorem streamAngular_eq_polar (third : Bool) (z : List Bool) {k : ℕ}
    (hphase : streamIsPhase third z k = false) :
    streamAngular third z k = inputOccurrenceCount z + streamRadial third z k := by
  have hp : ¬ (inputWordLength (tailWord third) z ≤ k ∧
      k < inputWordLength (tailWord third) z + inputDimension z) := of_decide_eq_false hphase
  by_cases htail : k < inputWordLength (tailWord third) z
  · simp only [streamAngular, streamRadial, ite_eq_left htail]
  · by_cases hmiddle : k < inputWordLength (tailWord third) z + inputDimension z
    · exact (hp ⟨by omega, hmiddle⟩).elim
    · simp only [streamAngular, streamRadial, ite_eq_right htail, ite_eq_right hmiddle]

/-- A phase coordinate belongs to the corresponding terminal source block. -/
theorem streamAngular_eq_phase (third : Bool) (z : List Bool) {k : ℕ}
    (hphase : streamIsPhase third z k = true) :
    streamAngular third z k = 2 * inputOccurrenceCount z +
      (if third then inputDimension z else 0) + streamActive third z k := by
  have hp : inputWordLength (tailWord third) z ≤ k ∧
      k < inputWordLength (tailWord third) z + inputDimension z := of_decide_eq_true hphase
  simp only [streamAngular, streamActive, ite_eq_right (not_lt.mpr hp.1),
    ite_eq_left hp.2]

/-- Every factor angle is an coordinate of the parsed geometric source. -/
theorem streamAngular_lt_dimension (third : Bool) (z : List Bool)
    (h : ValidPermutationTriple z) {k : ℕ} (hk : k < factorStreamLength third z) :
    streamAngular third z k < (inputWords z h).dimension := by
  change streamAngular third z k < (inputWords z h).size +
    ((inputWords z h).size + (inputDimension z + inputDimension z))
  rw [← inputOccurrenceCount_eq_size z h]
  cases hp : streamIsPhase third z k with
  | false =>
    rw [streamAngular_eq_polar third z hp]
    have hr := streamRadial_lt_occurrence third z hk hp
    omega
  | true =>
    rw [streamAngular_eq_phase third z hp]
    have ha := streamActive_lt_phase third z hp
    cases third <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> omega

/-- A rotation radius is an coordinate of the parsed geometric source. -/
theorem streamRadial_lt_dimension (third : Bool) (z : List Bool)
    (h : ValidPermutationTriple z) {k : ℕ} (hk : k < factorStreamLength third z)
    (hphase : streamIsPhase third z k = false) :
    streamRadial third z k < (inputWords z h).dimension := by
  have hr := streamRadial_lt_occurrence third z hk hphase
  change streamRadial third z k < (inputWords z h).size +
    ((inputWords z h).size + (inputDimension z + inputDimension z))
  rw [← inputOccurrenceCount_eq_size z h]
  omega

/-- A rotation always has distinct radius and angular coordinates. -/
theorem streamRadial_ne_angular (third : Bool) (z : List Bool) {k : ℕ}
    (hk : k < factorStreamLength third z)
    (hphase : streamIsPhase third z k = false) :
    streamRadial third z k ≠ streamAngular third z k := by
  rw [streamAngular_eq_polar third z hphase]
  have hr := streamRadial_lt_occurrence third z hk hphase
  omega

/-- Metadata on the initial block is the forward tail occurrence and its adjoint. -/
theorem streamMetadata_tail (third : Bool) (z : List Bool) {q : ℕ}
    (hq : q < inputWordLength (tailWord third) z) :
    let k := q
    streamIsPhase third z k = false ∧ streamIsAdjoint third z k = true ∧
      streamActive third z k = inputWordLabel (tailWord third) q z ∧
      streamRadial third z k = tailOccurrenceOffset third z + q ∧
      streamAngular third z k = inputOccurrenceCount z + (tailOccurrenceOffset third z + q) := by
  dsimp only
  have hphase : ¬ (inputWordLength (tailWord third) z ≤ q ∧
      q < inputWordLength (tailWord third) z + inputDimension z) := by omega
  simp only [streamIsPhase, streamIsAdjoint, streamActive, streamRadial, streamAngular,
    hq, hphase, decide_false, decide_true, ite_true, and_self]

/-- Metadata on the middle block is the corresponding independent diagonal phase. -/
theorem streamMetadata_phase (third : Bool) (z : List Bool) {q : ℕ}
    (hq : q < inputDimension z) :
    let k := inputWordLength (tailWord third) z + q
    streamIsPhase third z k = true ∧ streamIsAdjoint third z k = false ∧
      streamActive third z k = q ∧ streamRadial third z k = 0 ∧
      streamAngular third z k = 2 * inputOccurrenceCount z +
        (if third then inputDimension z else 0) + q := by
  dsimp only
  have htail : ¬ inputWordLength (tailWord third) z + q <
      inputWordLength (tailWord third) z := by omega
  have hmiddle : inputWordLength (tailWord third) z + q <
      inputWordLength (tailWord third) z + inputDimension z := by omega
  have hphase : inputWordLength (tailWord third) z ≤ inputWordLength (tailWord third) z + q ∧
      inputWordLength (tailWord third) z + q <
        inputWordLength (tailWord third) z + inputDimension z := by omega
  simp only [streamIsAdjoint, streamActive, streamRadial, streamAngular, streamIsPhase,
    htail, hmiddle, hphase, Nat.add_sub_cancel_left, decide_false, decide_true,
    ite_false, ite_true, and_self]

/-- Metadata on the final block reads the first word in reverse occurrence order. -/
theorem streamMetadata_first (third : Bool) (z : List Bool) {q : ℕ}
    (hq : q < inputWordLength 0 z) :
    let k := inputWordLength (tailWord third) z + inputDimension z +
      (inputWordLength 0 z - 1 - q)
    streamIsPhase third z k = false ∧ streamIsAdjoint third z k = false ∧
      streamActive third z k = inputWordLabel 0 q z ∧ streamRadial third z k = q ∧
      streamAngular third z k = inputOccurrenceCount z + q := by
  dsimp only
  let k := inputWordLength (tailWord third) z + inputDimension z +
    (inputWordLength 0 z - 1 - q)
  have htail : ¬ k < inputWordLength (tailWord third) z := by dsimp only [k]; omega
  have hmiddle : ¬ k < inputWordLength (tailWord third) z + inputDimension z := by
    dsimp only [k]
    omega
  have hquery : firstWordQuery third z k = q := by unfold firstWordQuery k; omega
  change streamIsPhase third z k = false ∧ streamIsAdjoint third z k = false ∧
    streamActive third z k = inputWordLabel 0 q z ∧ streamRadial third z k = q ∧
    streamAngular third z k = inputOccurrenceCount z + q
  simp only [streamIsAdjoint, streamActive, streamRadial, streamAngular, streamIsPhase,
    htail, hmiddle, hquery, and_false, decide_false, ite_false, and_self]

end Sandwich
