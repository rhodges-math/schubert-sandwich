import SchubertSandwich.RelativizedClasses.CertificateSetup
import SchubertSandwich.RelativizedClasses.CertificateChoices
import SchubertSandwich.RelativizedClasses.TapeTransport

/-!
# The complete bounded certificate machine

The unary budget setup precedes bounded witness generation and ordinary verification. Tape-count
associativity transports the setup into the verifier's physical placement without changing any tape.
-/

namespace RelativizedClasses

open Complexity
open Complexity.TM

/-- The counter's physical index in the verifier placement layout. -/
def placedCounter (nf kv : ℕ) : Fin ((nf + 2) + (kv + 1) + 0) := ⟨nf, by omega⟩

/-- The witness's physical index in the verifier placement layout. -/
def placedWitness (nf kv : ℕ) : Fin ((nf + 2) + (kv + 1) + 0) := ⟨nf + 1, by omega⟩

/-- The physical counter and witness tapes are distinct. -/
theorem placedCounter_ne_witness (nf kv : ℕ) : placedCounter nf kv ≠ placedWitness nf kv := by
  intro heq
  have hv := congrArg Fin.val heq
  simp only [placedCounter, placedWitness] at hv
  omega

/-- The setup machine, with its tape count associated as the verifier block expects. -/
def placedSetup {nf : ℕ} (budget : TM nf) (kv : ℕ) : TM ((nf + 2) + (kv + 1) + 0) :=
  transportMachine (certificateTapeCount_eq nf kv) (certificateSetupTM budget kv)

/-- Run the deterministic budget setup and then the bounded nondeterministic verifier. -/
def certificateMachine {nf kv : ℕ} (budget : TM nf) (verifier : TM kv) :
    NTM ((nf + 2) + (kv + 1) + 0) :=
  sequenceMachine (placedSetup budget kv).toNTM
    (certificateChoicesMachine verifier (nf + 2) (placedCounter nf kv) (placedWitness nf kv))

/-- Transporting the setup endpoint gives precisely the bounded guessing input predicate. -/
theorem placedSetup_ready {nf kv total : ℕ} (budget : TM nf) (x : List Bool)
    (c : Cfg (certificateTapeCount nf kv) (certificateSetupTM budget kv).Q)
    (h : CertificateReady nf kv total x c.input c.work c.output) :
    let transported := transportConfiguration (certificateTapeCount_eq nf kv)
      (certificateSetupTM budget kv) c
    GuessingFrame (nf + 2) (placedCounter nf kv) (placedWitness nf kv) total x
      transported.input transported.work transported.output := by
  dsimp only
  rw [transportConfiguration_input, transportConfiguration_output]
  have hcounter : Fin.cast (certificateTapeCount_eq nf kv).symm (placedCounter nf kv) =
      certificateCounterIdx nf kv := by apply Fin.ext; rfl
  have hwitness : Fin.cast (certificateTapeCount_eq nf kv).symm (placedWitness nf kv) =
      certificateWitnessIdx nf kv := by
    apply Fin.ext
    simp only [Fin.val_cast, placedWitness, certificateWitnessIdx_val]
  have hpair : Fin.cast (certificateTapeCount_eq nf kv).symm
      (placeWorkIdx (nf + 2) 0 (Fin.last kv)) = certificatePairIdx nf kv := by
    apply Fin.ext
    simp only [Fin.val_cast, placeWorkIdx, Fin.val_last, certificatePairIdx_val]
    omega
  have hscratch : ∀ j : Fin kv, Fin.cast (certificateTapeCount_eq nf kv).symm
      (placeWorkIdx (nf + 2) 0 j.castSucc) = certificateVerifierIdx nf kv j := by
    intro j
    apply Fin.ext
    simp only [Fin.val_cast, placeWorkIdx, Fin.val_castSucc, certificateVerifierIdx_val]
  refine ⟨?_, h.input_eq, ?_, ?_, ?_, h.output_eq, ?_⟩
  · rw [transportConfiguration_work, hcounter]
    exact h.counter
  · rw [transportConfiguration_work, hwitness, witnessTape_nil]
    exact h.witness_eq
  · rw [transportConfiguration_work, hpair]
    exact h.pair_eq
  · intro j
    rw [transportConfiguration_work, hscratch j]
    exact h.verifier_eq j
  · intro i
    rw [transportConfiguration_work]
    exact h.work_invariant _

/-- A fresh guessing input is unchanged by the ordinary phase boundary. -/
theorem GuessingFrame.boundary {k : ℕ} {pre : ℕ}
    {counter witness : Fin (pre + (k + 1) + 0)} {total : ℕ} {x : List Bool}
    {input output : Tape} {work : Fin (pre + (k + 1) + 0) → Tape}
    (h : GuessingFrame pre counter witness total x input work output) :
    GuessingFrame pre counter witness total x (transitionInput input)
      (fun i => transitionTape (work i)) (transitionTape output) := by
  refine ⟨?_, h.2.boundary⟩
  have heq : transitionTape (work counter) = work counter := transitionTape_eq_self
    ((h.2.2.2.2.2.2 counter).1.read_ne_start (h.2.2.2.2.2.2 counter).2)
  change (transitionTape (work counter)).HasUnaryCounter total
  rw [heq]
  exact h.1

/-- The transported setup reaches the same exact guessing boundary within its polynomial bound. -/
theorem placedSetup_reaches {nf : ℕ} (budget : TM nf) (kv : ℕ) (p T : Polynomial ℕ)
    (hbudget : budget.ComputesInTime
      (fun x => List.replicate (p.eval x.length) true) T.eval) (x : List Bool) :
    ∃ (c : Cfg ((nf + 2) + (kv + 1) + 0) (placedSetup budget kv).Q) (steps : ℕ),
      steps ≤ (certificateSetupTime T).eval x.length ∧
      (placedSetup budget kv).reachesIn steps ((placedSetup budget kv).initCfg x) c ∧
      (placedSetup budget kv).halted c ∧
      GuessingFrame (nf + 2) (placedCounter nf kv) (placedWitness nf kv) (p.eval x.length) x
        c.input c.work c.output := by
  obtain ⟨c, steps, hsteps, hreach, hhalt, hready⟩ :=
    certificateSetupTM_reaches budget kv p T hbudget x
  refine ⟨transportConfiguration (certificateTapeCount_eq nf kv)
    (certificateSetupTM budget kv) c, steps, hsteps, ?_, ?_, placedSetup_ready budget x c hready⟩
  · have h := transportMachine_reachesIn (certificateTapeCount_eq nf kv)
      (certificateSetupTM budget kv) hreach
    rw [transportConfiguration_init] at h
    exact h
  · exact transportMachine_halted (certificateTapeCount_eq nf kv) _ hhalt

end RelativizedClasses
