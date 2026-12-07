import SchubertSandwich.RelativizedClasses.CertificateMachine

/-!
# Soundness and completeness of the certificate computation

The complete machine halts on every path with the verifier output of a bounded certificate.
Every prescribed finite certificate is also realized by a suitable path after the deterministic
setup.
-/

namespace RelativizedClasses

open Complexity
open Complexity.TM

/-- The ordinary initialized input, blank work bank, and blank output tapes. -/
def InitialTapes {n : ℕ} (x : List Bool) (input : Tape) (work : Fin n → Tape)
    (output : Tape) : Prop :=
  input = Tape.init (x.map Γ.ofBool) ∧ work = (fun _ => Tape.init []) ∧ output = Tape.init []

/-- Exact composed bound for setup, bounded guessing, and certificate verification. -/
noncomputable def certificateRunTime (p setupTime : Polynomial ℕ)
    (verifyTime : ℕ → ℕ) (size : ℕ) : ℕ :=
  (certificateSetupTime setupTime).eval size + 1 +
    (p.eval size + 1 + 1 + certificateVerifyTime verifyTime size (p.eval size))

/-- Every choice sequence follows the same deterministic setup to its exact ready state. -/
theorem placedSetup_hoareTime {nf : ℕ} (budget : TM nf) (kv : ℕ) (p T : Polynomial ℕ)
    (hbudget : budget.ComputesInTime
      (fun x => List.replicate (p.eval x.length) true) T.eval) (x : List Bool) :
    (placedSetup budget kv).toNTM.HoareTime (InitialTapes x)
      (GuessingFrame (nf + 2) (placedCounter nf kv) (placedWitness nf kv) (p.eval x.length) x)
      ((certificateSetupTime T).eval x.length) := by
  obtain ⟨c, steps, hsteps, hreach, hhalt, hready⟩ :=
    placedSetup_reaches budget kv p T hbudget x
  intro input work output hpre choices
  rcases hpre with ⟨rfl, rfl, rfl⟩
  have htrace := (placedSetup budget kv).toNTM_trace_of_reachesIn hreach hhalt hsteps choices
  exact htrace.symm ▸ And.intro hhalt hready

/-- Every path halts with the ordinary verifier output of a certificate of the fixed bound. -/
theorem certificateMachine_hoareTime {nf kv : ℕ} (budget : TM nf) (verifier : TM kv)
    (p setupTime : Polynomial ℕ)
    (hbudget : budget.ComputesInTime
      (fun x => List.replicate (p.eval x.length) true) setupTime.eval)
    {f : List Bool → List Bool} {verifyTime : ℕ → ℕ}
    (hverify : verifier.ComputesInTime f verifyTime) (x : List Bool) :
    (certificateMachine budget verifier).HoareTime (InitialTapes x)
      (fun _ _ output => ∃ bits, bits.length = p.eval x.length ∧
        output.HasOutput (f (pair x bits)))
      (certificateRunTime p setupTime verifyTime x.length) := by
  apply sequenceMachine_hoareTime (placedSetup budget kv).toNTM
    (certificateChoicesMachine verifier (nf + 2) (placedCounter nf kv) (placedWitness nf kv))
    (placedSetup_hoareTime budget kv p setupTime hbudget x)
    (mid' := GuessingFrame (nf + 2) (placedCounter nf kv) (placedWitness nf kv)
      (p.eval x.length) x)
  · intro input work output hpre
    exact hpre.boundary
  · exact certificateChoices_hoareTime verifier (nf + 2) (placedCounter nf kv)
      (placedWitness nf kv) (placedCounter_ne_witness nf kv)
      (by simp only [placedCounter]; omega) (by simp only [placedWitness]; omega)
      hverify (p.eval x.length) x

/-- Every prescribed choice prefix occurs in the complete computation, after its setup phase. -/
theorem certificateMachine_path {nf kv : ℕ} (budget : TM nf) (verifier : TM kv)
    (p setupTime : Polynomial ℕ)
    (hbudget : budget.ComputesInTime
      (fun x => List.replicate (p.eval x.length) true) setupTime.eval)
    {f : List Bool → List Bool} {verifyTime : ℕ → ℕ}
    (hverify : verifier.ComputesInTime f verifyTime) (x : List Bool) (schedule : ℕ → Bool) :
    ∃ choices : Fin (certificateRunTime p setupTime verifyTime x.length) → Bool,
      ((certificateMachine budget verifier).trace
        (certificateRunTime p setupTime verifyTime x.length) choices
        ((certificateMachine budget verifier).initCfg x)).output.HasOutput
          (f (pair x (choicePrefix schedule (p.eval x.length)))) := by
  obtain ⟨c, steps, hsteps, hreach, hhalt, hready⟩ :=
    placedSetup_reaches budget kv p setupTime hbudget x
  let first := (placedSetup budget kv).toNTM
  let second := certificateChoicesMachine verifier (nf + 2)
    (placedCounter nf kv) (placedWitness nf kv)
  let firstBound := (certificateSetupTime setupTime).eval x.length
  let secondBound := p.eval x.length + 1 + 1 +
    certificateVerifyTime verifyTime x.length (p.eval x.length)
  let start := (placedSetup budget kv).initCfg x
  let reached := first.trace firstBound (fun _ => false) start
  have hreached : reached = c :=
    (placedSetup budget kv).toNTM_trace_of_reachesIn hreach hhalt hsteps (fun _ => false)
  have hfirst : first.halted reached := by rw [hreached]; exact hhalt
  have hready' : GuessingFrame (nf + 2) (placedCounter nf kv) (placedWitness nf kv)
      (p.eval x.length) x reached.input reached.work reached.output := by
    rw [hreached]
    exact hready
  obtain ⟨choices, hchosen⟩ := certificateChoices_path verifier (nf + 2)
    (placedCounter nf kv) (placedWitness nf kv) (placedCounter_ne_witness nf kv)
    (by simp only [placedCounter]; omega) (by simp only [placedWitness]; omega)
    hverify (p.eval x.length) x schedule (transitionInput reached.input)
    (fun i => transitionTape (reached.work i)) (transitionTape reached.output) hready'.boundary
  have hsecond := (certificateChoices_hoareTime verifier (nf + 2)
    (placedCounter nf kv) (placedWitness nf kv) (placedCounter_ne_witness nf kv)
    (by simp only [placedCounter]; omega) (by simp only [placedWitness]; omega)
    hverify (p.eval x.length) x) _ _ _ hready'.boundary choices
  let secondSchedule : ℕ → Bool := fun i =>
    if hi : i < secondBound then choices ⟨i, hi⟩ else false
  have heq : (fun i : Fin secondBound => secondSchedule i.val) = choices := by
    funext i
    simp only [secondSchedule, i.isLt, ↓reduceDIte]
    congr 1
  obtain ⟨wholeChoices, htrace⟩ := sequenceMachine_exists_path first second firstBound secondBound
    (fun _ => false) secondSchedule start hfirst (by simpa only [heq] using hsecond.1)
  refine ⟨wholeChoices, ?_⟩
  change ((sequenceMachine first second).trace _ wholeChoices
    (firstConfiguration first second start)).output.HasOutput _
  rw [htrace]
  change (second.trace secondBound (fun i => secondSchedule i.val)
    { state := second.qstart, input := transitionInput reached.input,
      work := fun i => transitionTape (reached.work i),
      output := transitionTape reached.output }).output.HasOutput _
  rw [heq]
  exact hchosen

end RelativizedClasses
