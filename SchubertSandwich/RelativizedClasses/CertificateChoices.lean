import SchubertSandwich.RelativizedClasses.GuessCertificate
import SchubertSandwich.RelativizedClasses.NondeterministicExists

/-!
# Guessing and checking fixed-length certificates

Every computation path produces a certificate of the prescribed length and runs the ordinary
verifier on it. Conversely, every finite choice prefix has a path with that verifier output.
-/

namespace RelativizedClasses

open Complexity
open Complexity.TM

/-- Time for witness rewinding, pair construction, and the original verifier. -/
def certificateVerifyTime (time : ℕ → ℕ) (size total : ℕ) : ℕ :=
  total + 3 + 1 + (pairBuildTime size total + 1 + time (2 * size + 2 + total))

/-- Generate a bounded certificate and then execute the ordinary verification tail. -/
def certificateChoicesMachine {k : ℕ} (machine : TM k) (pre : ℕ)
    (counter witness : Fin (pre + (k + 1) + 0)) : NTM (pre + (k + 1) + 0) :=
  sequenceMachine (guessMachine counter witness) (certificateTailMachine machine pre witness)

/-- Every bounded guessing-and-verification path has the output of a certificate of that length. -/
theorem certificateChoices_hoareTime {k : ℕ} (machine : TM k) (pre : ℕ)
    (counter witness : Fin (pre + (k + 1) + 0)) (hne : counter ≠ witness)
    (hcounter : counter.val < pre) (hwitness : witness.val < pre)
    {f : List Bool → List Bool} {time : ℕ → ℕ}
    (hcomp : machine.ComputesInTime f time) (total : ℕ) (x : List Bool) :
    (certificateChoicesMachine machine pre counter witness).HoareTime
      (GuessingFrame pre counter witness total x)
      (fun _ _ output => ∃ bits, bits.length = total ∧ output.HasOutput (f (pair x bits)))
      (total + 1 + 1 + certificateVerifyTime time x.length total) := by
  apply sequenceMachine_hoareTime (guessMachine counter witness)
    (certificateTailMachine machine pre witness)
    (mid := fun input work output => ∃ bits, bits.length = total ∧
      GeneratedCertificateFrame pre witness x bits input work output)
    (mid' := fun input work output => ∃ bits, bits.length = total ∧
      GeneratedCertificateFrame pre witness x bits input work output)
  · intro input work output hpre choices
    let schedule : ℕ → Bool := fun i =>
      if hi : i < total + 1 then choices ⟨i, hi⟩ else false
    have heq : (fun i : Fin (total + 1) => schedule i.val) = choices := by
      funext i
      simp only [schedule, i.isLt, ↓reduceDIte]
    have hrun := guessCertificate_run pre counter witness hne hcounter hwitness
      total x schedule input work output hpre
    simp only [heq] at hrun
    exact ⟨hrun.1, choicePrefix schedule total, List.length_ofFn, hrun.2⟩
  · intro input work output hpost
    obtain ⟨bits, hlength, hbits⟩ := hpost
    exact ⟨bits, hlength, hbits.boundary⟩
  · intro input work output hpre choices
    obtain ⟨bits, hlength, hbits⟩ := hpre
    have htail : (certificateTailMachine machine pre witness).HoareTime
        (GeneratedCertificateFrame pre witness x bits)
        (fun _ _ output => output.HasOutput (f (pair x bits)))
        (certificateVerifyTime time x.length total) := by
      simpa only [certificateVerifyTime, pair_length, hlength] using
        certificateTail_hoareTime machine pre witness hwitness hcomp x bits
    have hrun := htail input work output hbits choices
    exact ⟨hrun.1, bits, hlength, hrun.2⟩

/-- Any prescribed choice prefix occurs in a path of the full bounded verifier. -/
theorem certificateChoices_path {k : ℕ} (machine : TM k) (pre : ℕ)
    (counter witness : Fin (pre + (k + 1) + 0)) (hne : counter ≠ witness)
    (hcounter : counter.val < pre) (hwitness : witness.val < pre)
    {f : List Bool → List Bool} {time : ℕ → ℕ}
    (hcomp : machine.ComputesInTime f time) (total : ℕ) (x : List Bool)
    (schedule : ℕ → Bool) (input : Tape) (work : Fin (pre + (k + 1) + 0) → Tape)
    (output : Tape) (hpre : GuessingFrame pre counter witness total x input work output) :
    ∃ choices : Fin (total + 1 + 1 + certificateVerifyTime time x.length total) → Bool,
      let final := (certificateChoicesMachine machine pre counter witness).trace
        (total + 1 + 1 + certificateVerifyTime time x.length total) choices
        { state := (certificateChoicesMachine machine pre counter witness).qstart,
          input := input, work := work, output := output }
      final.output.HasOutput (f (pair x (choicePrefix schedule total))) := by
  let first := guessMachine counter witness
  let second := certificateTailMachine machine pre witness
  let start : Cfg (pre + (k + 1) + 0) first.Q :=
    { state := false, input := input, work := work, output := output }
  let reached := first.trace (total + 1) (fun i => schedule i.val) start
  have hfirst := guessCertificate_run pre counter witness hne hcounter hwitness
    total x schedule input work output hpre
  have htail : second.HoareTime
      (GeneratedCertificateFrame pre witness x (choicePrefix schedule total))
      (fun _ _ output => output.HasOutput (f (pair x (choicePrefix schedule total))))
      (certificateVerifyTime time x.length total) := by
    simpa only [certificateVerifyTime, pair_length, choicePrefix, List.length_ofFn] using
      certificateTail_hoareTime machine pre witness hwitness hcomp x (choicePrefix schedule total)
  have hsecond := htail (transitionInput reached.input)
    (fun i => transitionTape (reached.work i)) (transitionTape reached.output)
    hfirst.2.boundary (fun _ => false)
  obtain ⟨choices, htrace⟩ := sequenceMachine_exists_path first second (total + 1)
    (certificateVerifyTime time x.length total) schedule (fun _ => false) start
    hfirst.1 hsecond.1
  refine ⟨choices, ?_⟩
  change ((sequenceMachine first second).trace _ choices
    (firstConfiguration first second start)).output.HasOutput _
  rw [htrace]
  exact hsecond.2

end RelativizedClasses
