import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.RecordStack
import SchubertSandwich.RelativizedClasses.CircuitIteration.Basic

/-! # Bounds on the runs of a length-capped word transition -/

namespace RelativizedClasses

open Complexity CircuitIteration Function

/-- Apply a word update or return the rejecting verdict if it exceeds the word bound. -/
def cappedWordNext (step : List Bool → List Bool) (limit : ℕ) (state : List Bool) : List Bool :=
  let next := step state
  if next.length ≤ limit then next else finalWord false

/-- A word of bounded length codes into a power-of-two set using a separator bit. -/
def boundedWordNumber (limit : ℕ) (word : {w : List Bool // w.length ≤ limit}) :
    Fin (2 ^ (limit + 1)) :=
  ⟨Nat.fromBitsLE word.val + 2 ^ word.val.length, by
    have h := Nat.fromBitsLE_lt_pow_length word.val
    have hp : 2 ^ (word.val.length + 1) ≤ (2 : ℕ) ^ (limit + 1) :=
      Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right word.property 1)
    rw [pow_succ] at hp
    omega⟩

/-- The highest separator bit recovers the length, and the lower bits recover the word. -/
theorem boundedWordNumber_injective (limit : ℕ) : Injective (boundedWordNumber limit) := by
  intro x y he
  have h := congrArg Fin.val he
  change Nat.fromBitsLE x.val + 2 ^ x.val.length = Nat.fromBitsLE y.val + 2 ^ y.val.length at h
  have hlt (a b : List Bool) (hsmall : a.length < b.length) :
      Nat.fromBitsLE a + 2 ^ a.length < Nat.fromBitsLE b + 2 ^ b.length := by
    have hval := Nat.fromBitsLE_lt_pow_length a
    have hp : (2 : ℕ) ^ (a.length + 1) ≤ 2 ^ b.length :=
      Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt hsmall)
    rw [pow_succ] at hp
    omega
  have hlen : x.val.length = y.val.length := by
    rcases lt_trichotomy x.val.length y.val.length with h₁ | heq | h₂
    · exact (ne_of_lt (hlt x.val y.val h₁) h).elim
    · exact heq
    · exact (ne_of_lt (hlt y.val x.val h₂) h.symm).elim
  apply Subtype.ext
  apply Nat.fromBitsLE_inj_of_length_eq hlen
  rw [hlen] at h
  exact Nat.add_right_cancel h

/-- The length cap is preserved on all steps, including malformed packed states. -/
theorem cappedWordNext_length_le (step : List Bool → List Bool) {limit : ℕ} (hlimit : 2 ≤ limit)
    (state : List Bool) : (cappedWordNext step limit state).length ≤ limit := by
  unfold cappedWordNext
  dsimp only
  split
  · assumption
  · exact hlimit

/-- Any accepting capped orbit visits its accepting word before the binary clock expires. -/
theorem cappedWordNext_firstHit (step : List Bool → List Bool) {limit : ℕ}
    (hlimit : 2 ≤ limit) (start : List Bool) (hstart : start.length ≤ limit) :
    (∃ t, (cappedWordNext step limit)^[t] start = finalWord true) ↔
      ∃ t ≤ (2 : ℕ) ^ (limit + 1), (cappedWordNext step limit)^[t] start = finalWord true := by
  classical
  let S := {w : List Bool // w.length ≤ limit}
  let _ : Finite S := Finite.of_injective (boundedWordNumber limit) (boundedWordNumber_injective
    limit)
  let _ : Fintype S := Fintype.ofFinite S
  let next (w : S) : S :=
    ⟨cappedWordNext step limit w.val, cappedWordNext_length_le step hlimit w.val⟩
  let test (w : S) := decide (w.val = finalWord true)
  let init : S := ⟨start, hstart⟩
  have hval (t : ℕ) : (next^[t] init).val = (cappedWordNext step limit)^[t] start := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact congrArg (cappedWordNext step limit) ih
  have cardBound : Fintype.card S ≤ 2 ^ (limit + 1) := by
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective (boundedWordNumber limit) (boundedWordNumber_injective limit)
  constructor
  · rintro ⟨t, ht⟩
    have h : ∃ j, test (next^[j] init) = true := ⟨t, by simp [test, hval, ht]⟩
    obtain ⟨j, hj, htest⟩ := (existsHit_iff_lt_card next test init).mp h
    exact ⟨j, hj.le.trans cardBound, by simpa only [test, decide_eq_true_eq, hval] using htest⟩
  · rintro ⟨t, _, ht⟩
    exact ⟨t, ht⟩

end RelativizedClasses
