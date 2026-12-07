import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Carry.AdderGateSelection
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.LinearDescriptorBasics
import Mathlib.Tactic.IntervalCases
import SchubertSandwich.LinearProgramming.Words.Basic

/-! # A bounded control word for selecting a named tape operand -/

namespace RelativizedClasses

open Complexity

/-- The logical slots of the twelve packed carry operands. -/
def carryOperandSlots : CarryWireOperands ℕ :=
  ⟨0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11⟩

/-- The control word names registers, preserving their original packed address strings. -/
def carryGatePlan (stage bank : ℕ) (less result : Bool) : AddressedGate :=
  carryChoose .constant .copy .neg .conj .disj carryOperandSlots stage bank less result

/-- The selector uses a unary stage, a canonical bank, and two Boolean comparison flags. -/
def carryControlWord (stage bank : ℕ) (less result : Bool) : List Bool :=
  pair (List.replicate stage true) (pair bank.bits [less, result])

private theorem carryControlWord_eq_iff (a b : ℕ × ℕ × Bool × Bool) :
    carryControlWord a.1 a.2.1 a.2.2.1 a.2.2.2 =
      carryControlWord b.1 b.2.1 b.2.2.1 b.2.2.2 ↔ a = b := by
  constructor
  · intro same
    obtain ⟨stage, remaining⟩ := pair_inj same
    have st : a.1 = b.1 := by
      simpa only [List.length_replicate] using congrArg List.length stage
    obtain ⟨bank, flags⟩ := pair_inj remaining
    have bk : a.2.1 = b.2.1 := by
      simpa only [Nat.fromBitsLE_bits] using congrArg Nat.fromBitsLE bank
    simp only [List.cons.injEq, and_true] at flags
    exact Prod.ext st (Prod.ext bk (Prod.ext flags.1 flags.2))
  · intro same
    rw [same]

private def carryControls : List (ℕ × ℕ × Bool × Bool) :=
  (List.range 10).flatMap fun stage =>
    (List.range 7).flatMap fun bank =>
      [false, true].flatMap fun less => [false, true].map fun result => (stage, bank, less, result)

private def makeControlEntries : List (ℕ × ℕ × Bool × Bool) → List (List Bool × List Bool) :=
  List.map fun v =>
    (carryControlWord v.1 v.2.1 v.2.2.1 v.2.2.2,
      (carryGatePlan v.1 v.2.1 v.2.2.1 v.2.2.2).word)

private def listWordLookup (word : List Bool) : List (List Bool × List Bool) → List Bool
  | [] => []
  | entry :: rest => if word = entry.1 then entry.2 else listWordLookup word rest

private theorem listWordLookup_mem_FP (entries : List (List Bool × List Bool)) :
    (fun word => listWordLookup word entries) ∈ FP := by
  induction entries with
  | nil => exact constFn_mem_FP _
  | cons entry rest ih =>
    exact (LinearProgramming.FPPred.eqString id_mem_FP (constFn_mem_FP entry.1)).ite_mem_FP
      (constFn_mem_FP entry.2) ih

private theorem lookupControl_eq (entries : List (ℕ × ℕ × Bool × Bool))
    (v : ℕ × ℕ × Bool × Bool) (found : v ∈ entries) :
    listWordLookup (carryControlWord v.1 v.2.1 v.2.2.1 v.2.2.2) (makeControlEntries entries) =
      (carryGatePlan v.1 v.2.1 v.2.2.1 v.2.2.2).word := by
  induction entries with
  | nil => simp at found
  | cons first rest ih =>
    by_cases eq : v = first
    · subst first
      simp [makeControlEntries, listWordLookup]
    · have unequal := fun h => eq ((carryControlWord_eq_iff v first).mp h)
      have tail : v ∈ rest := (List.mem_cons.mp found).resolve_left eq
      simpa only [makeControlEntries, List.map_cons, listWordLookup, ite_eq_right unequal]
        using ih tail

end RelativizedClasses
