import SchubertSandwich.Paper.SignedCoefficientTraceLayout

/-! # Correctness of the checkpoint verifier for a single execution word -/

noncomputable section

namespace Sandwich

open Encodings SchubertPolynomial Schubert.FinPermutation

/-- The finite adjacent positions executed by one of the three phases. -/
abbrev dividedInputWord (word : Fin 3) (z : List Bool) (h : ValidPermutationTriple z) :=
  coefficientDDWord (dividedInputPermutation word z h)

private theorem dividedPhaseChoice_bound (word : Fin 3) (z bits : List Bool)
    (h : ValidPermutationTriple z) (hc : DividedPhaseChecked word z bits)
    (j : Fin (dividedInputWord word z h).length) :
    dividedPhaseCell (inputDimension z) bits j.val 0 < 2 * inputDimension z + 1 := by
  have hl := dividedWordLength_eq word z h
  have hj : j.val < dividedWordLength word z := by rw [hl]; exact j.isLt
  exact (hc.2.2.2 j.val hj).1

/-- Read the finite branch word from a checked phase. -/
def decodedDividedChoices (word : Fin 3) (z bits : List Bool)
    (h : ValidPermutationTriple z) (hc : DividedPhaseChecked word z bits) :
    Fin (dividedInputWord word z h).length → Fin (2 * inputDimension z + 1) :=
  fun j => ⟨dividedPhaseCell (inputDimension z) bits j.val 0,
    dividedPhaseChoice_bound word z bits h hc j⟩

/-- Read the finite checkpoint sequence from its rows. -/
def decodedDividedTrace (word : Fin 3) (z bits : List Bool) (h : ValidPermutationTriple z) :
    Fin ((dividedInputWord word z h).length + 1) → DividedPathState (inputDimension z) :=
  fun j => dividedPhaseState (inputDimension z) bits j.val

/-- Local acceptance of a phase gives a legal trace of its decoded branch word. -/
theorem decodedDividedTrace_valid (word : Fin 3) (z bits : List Bool)
    (h : ValidPermutationTriple z) (hc : DividedPhaseChecked word z bits) :
    let trace := decodedDividedTrace word z bits h
    DividedTraceValid (dividedInputWord word z h) (decodedDividedChoices word z bits h hc)
      (trace 0) trace := by
  refine ⟨rfl, fun j => ?_⟩
  have hl := dividedWordLength_eq word z h
  have hj : j.val < dividedWordLength word z := by rw [hl]; exact j.isLt
  have hraw := (hc.2.2.2 j.val hj).2
  rw [dividedWordLabel_eq word z h j] at hraw
  exact (dividedPhaseStep_iff _ j.val bits (hc.2.2.1 (j.val + 1) (by omega)).1).mp hraw

/-- A checked phase is the unique canonical string for its branch word and checkpoints. -/
theorem decodedDividedPhase_recover (word : Fin 3) (z bits : List Bool)
    (h : ValidPermutationTriple z) (hc : DividedPhaseChecked word z bits) :
    encodeDividedPhase (decodedDividedChoices word z bits h hc)
      (decodedDividedTrace word z bits h) = bits := by
  let n := inputDimension z
  let len := (dividedInputWord word z h).length
  have hlen : dividedWordLength word z = len := dividedWordLength_eq word z h
  refine encodeDividedPhase_recover bits ?_ ?_ ?_ ?_ _ (fun _ => rfl)
  · simpa only [hlen] using hc.1
  · exact fun j hj => (hc.2.2.1 j (by rw [hlen]; exact hj)).1
  · exact fun j hj => (hc.2.2.1 j (by rw [hlen]; exact hj)).2
  · simpa only [hlen] using hc.2.1

/-- The state sign in a canonical string is represented by zero or one. -/
theorem dividedPhaseSign_encode {n len : ℕ} (choices : Fin len → Fin (2 * n + 1))
    (trace : Fin (len + 1) → DividedPathState n)
    (hb : ∀ row i, (trace row).2 i < dividedFieldLimit n) (r : Fin (len + 1)) :
    dividedPhaseCell n (encodeDividedPhase choices trace) r.val 1 = (trace r).1.toNat := by
  exact dividedPhaseCell_encode choices trace hb r 1

/-- A canonical encoding of a legal bounded trace passes the entire phase check. -/
theorem encodedDividedPhase_valid (word : Fin 3) (z : List Bool) (h : ValidPermutationTriple z)
    (choices : Fin (dividedInputWord word z h).length → Fin (2 * inputDimension z + 1))
    (start : DividedPathState (inputDimension z))
    (trace : Fin ((dividedInputWord word z h).length + 1) → DividedPathState (inputDimension z))
    (ht : DividedTraceValid (dividedInputWord word z h) choices start trace)
    (hb : ∀ j i, (trace j).2 i < dividedFieldLimit (inputDimension z)) :
    DividedPhaseChecked word z (encodeDividedPhase choices trace) := by
  let n := inputDimension z
  let len := (dividedInputWord word z h).length
  let bits := encodeDividedPhase choices trace
  have hlen : dividedWordLength word z = len := dividedWordLength_eq word z h
  have hs (j : Fin (len + 1)) : dividedPhaseCell n bits j.val 1 ≤ 1 := by
    rw [dividedPhaseSign_encode choices trace hb j]
    cases (trace j).1 <;> decide
  have hv (j : Fin (len + 1)) (i : Fin n) :
      dividedPhaseCell n bits j.val (i.val + 2) < dividedFieldLimit n := by
    have he := congrArg (fun state : DividedPathState n => state.2 i)
      (dividedPhaseState_encode choices trace hb j)
    exact he.trans_lt (hb j i)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hlen]
    exact encodeDividedPhase_length choices trace
  · rw [hlen]
    exact dividedPhaseLastChoice_encode choices trace hb
  · intro j hj
    rw [hlen] at hj
    exact ⟨hs ⟨j, hj⟩, fun i hi => hv ⟨j, hj⟩ ⟨i, hi⟩⟩
  · intro j hj
    rw [hlen] at hj
    let k : Fin len := ⟨j, hj⟩
    refine ⟨?_, ?_⟩
    · change dividedPhaseCell n bits k.val 0 < _
      rw [dividedPhaseChoice_encode choices trace hb k]
      exact (choices k).isLt
    · rw [show j = k.val from rfl, dividedWordLabel_eq word z h k]
      apply (dividedPhaseStep_iff _ k.val bits (hs k.succ)).mpr
      have hcurrent := dividedPhaseState_encode choices trace hb k.castSucc
      have hnext := dividedPhaseState_encode choices trace hb k.succ
      change dividedPhaseState n bits k.val = trace k.castSucc at hcurrent
      change dividedPhaseState n bits (k.val + 1) = trace k.succ at hnext
      rw [dividedPhaseChoice_encode choices trace hb k, hcurrent, hnext]
      exact ht.2 k

end Sandwich
