import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.RegisterPhasePlacement
import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.CompactArithmeticClock
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.UnaryRegisterPreparation
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.TransformRegister
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.RunRegisterBounds
import Mathlib.Tactic.FinCases

/-! # Initializing packed arithmetic control registers -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Place a checked binary-to-unary spool into two work slots. -/
theorem unaryClock_placed {n inputLength capacity : ℕ} (slots : Fin 2 ↪ Fin n)
    (frame : MachineTapes n) (ready : RegisterFrameReady frame inputLength capacity)
    (bits : List Bool) (stored : frame.work (slots 0) = registerWord bits)
    (blank : frame.work (slots 1) = parkedBlank)
    (budget : 2 * (Nat.fromBitsLE bits + bits.length + 4) + 2 ≤ capacity) :
    ∃ finish, WorkspaceBetween (embedWorkTM prepareUnaryRegisterTM slots) frame finish
      inputLength capacity ∧ RegisterFrameReady finish inputLength capacity ∧
      finish.input = frame.input ∧
      finish.work (slots 1) = registerWord (List.replicate (Nat.fromBitsLE bits) true) ∧
      ∀ i, i ∉ Set.range slots → finish.work i = frame.work i := by
  obtain ⟨localLast, localRun, input, output, unary, parked, markers⟩ :=
    prepareUnaryRegister_run frame.input ready.parked.1 ready.markers.1 bits inputLength
      ready.inputHead
  let finish := localLast.embed slots frame.work
  have run : WorkspaceBetween (embedWorkTM prepareUnaryRegisterTM slots) frame finish
      inputLength capacity :=
    (localRun.mono budget).placed ready le_rfl slots rfl ready.outputBlank.symm (by
      intro i
      fin_cases i
      · exact stored.symm
      · exact blank.symm)
  have localBound : RegisterFrameReady localLast inputLength capacity := by
    refine ⟨parked, markers, ?_, by rw [input]; exact ready.inputHead, output⟩
    apply (localRun.mono budget).registersFit
    intro i
    have val : bits.length < capacity := by omega
    fin_cases i
    · refine ⟨by change 1 ≤ capacity; omega, fun j beyond => ?_⟩
      exact registerWord_blank_after j (by omega : bits.length < j)
    · refine ⟨by change 1 ≤ capacity; omega, fun j beyond => ?_⟩
      exact registerWord_blank_after (word := []) j (by simp; omega)
  refine ⟨finish, run, localBound.embed ready slots, input, ?_,
    fun _ outside => MachineTapes.embed_outside _ _ _ outside⟩
  rw [show finish.work (slots 1) = localLast.work 1 from MachineTapes.embed_at _ _ _ _,
    unary, registerWord_replicate_true]

/-- A verified linear-time word machine is available with its linear clock intact. -/
theorem LinearTimeWord.registerTransformTime {f : List Bool → List Bool} (writer
    : LinearTimeWord f) :
    ∃ (operation : RegisterTransform f) (coefficient : ℕ), 0 < coefficient ∧
      ∀ n, operation.timeBound.eval n = coefficient * (n + 1) := by
  obtain ⟨n, machine, coefficient, positive, computes⟩ := writer
  let time := Polynomial.C coefficient * (Polynomial.X + 1)
  have exactTime (m : ℕ) : time.eval m = coefficient * (m + 1) := by simp [time]
  let operation : RegisterTransform f := ⟨n, machine, time, by simpa only [exactTime] using
    computes⟩
  exact ⟨operation, coefficient, positive, exactTime⟩

/-- A compact input shape may be canonicalized before its short binary register callbacks. -/
theorem RegisterTransform.time_on_short_field {f : List Bool → List Bool}
    (operation : RegisterTransform f) (constant : ℕ) :
    ∃ factor : ℕ, 0 < factor ∧
      ∀ exponent length, length ≤ constant * (exponent.size + 1) →
        1 + operation.timeBound.eval length ≤ factor * (exponent + 1) := by
  obtain ⟨factor, positive, enough⟩ := registerPolynomial_on_binarySize operation.timeBound constant
  refine ⟨factor + 1, by omega, fun exponent length short => ?_⟩
  have time := enough exponent length short
  rw [Nat.add_mul, Nat.one_mul]
  omega

end RelativizedClasses
