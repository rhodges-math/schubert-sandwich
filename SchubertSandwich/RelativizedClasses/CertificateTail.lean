import SchubertSandwich.RelativizedClasses.CertificateVerifier
import SchubertSandwich.RelativizedClasses.GuessTape
import Complexitylib.Models.TuringMachine.Subroutines.Internal

/-!
# Rewinding and verifying a generated certificate

The guessing phase leaves its witness head after the last written bit. Rewinding that head, building
the ordinary paired input, and running the saved-input verifier gives the original Boolean output.
-/

namespace RelativizedClasses

open Complexity
open Complexity.TM

/-- The certificate layout immediately after its last guessed bit has been written. -/
def GeneratedCertificateFrame {k : ℕ} (pre : ℕ)
    (witness : Fin (pre + (k + 1) + 0)) (x bits : List Bool)
    (input : Tape) (work : Fin (pre + (k + 1) + 0) → Tape) (output : Tape) : Prop :=
  input = (Tape.init (x.map Γ.ofBool)).move .right ∧
  work witness = witnessTape bits ∧
  work (placeWorkIdx pre 0 (Fin.last k)) = (Tape.init []).move .right ∧
  (∀ j : Fin k, work (placeWorkIdx pre 0 j.castSucc) = (Tape.init []).move .right) ∧
  output = (Tape.init []).move .right ∧
  ∀ i, (work i).StartInvariant ∧ 1 ≤ (work i).head

/-- Rewind the generated witness without changing the represented certificate or fresh tapes. -/
theorem rewindWitness_hoareTime {k : ℕ} (pre : ℕ)
    (witness : Fin (pre + (k + 1) + 0)) (hwitness : witness.val < pre)
    (x bits : List Bool) :
    (rewindWorkTM witness).HoareTime (GeneratedCertificateFrame pre witness x bits)
      (CertificateFrame pre witness x bits) (bits.length + 3) := by
  let pairIndex := placeWorkIdx pre 0 (Fin.last k)
  have hpairNe : pairIndex ≠ witness := by
    intro heq
    have hv := congrArg Fin.val heq
    simp only [pairIndex, placeWorkIdx, Fin.val_last] at hv
    omega
  have hscratchNe : ∀ j : Fin k, placeWorkIdx pre 0 j.castSucc ≠ witness := by
    intro j heq
    have hv := congrArg Fin.val heq
    simp only [placeWorkIdx, Fin.val_castSucc] at hv
    omega
  let P : Complexity.TapePred (pre + (k + 1) + 0) := fun input work output =>
    input = (Tape.init (x.map Γ.ofBool)).move .right ∧
    (work witness).cells = (Tape.init (bits.map Γ.ofBool)).cells ∧
    work pairIndex = (Tape.init []).move .right ∧
    (∀ j : Fin k, work (placeWorkIdx pre 0 j.castSucc) = (Tape.init []).move .right) ∧
    output = (Tape.init []).move .right ∧
    (∀ i, (work i).StartInvariant) ∧
    ∀ i, i ≠ witness → 1 ≤ (work i).head
  have hpreserve : ∀ input work output input' work' output', P input work output →
      (work' witness).cells = (work witness).cells → (work' witness).head = 1 →
      (∀ i, i ≠ witness → work' i = work i) → input' = input →
      output'.cells = output.cells → output'.head = output.head → P input' work' output' := by
    intro input work output input' work' output' hp hcells _ hother hin houtc houth
    refine ⟨hin.trans hp.1, hcells.trans hp.2.1, ?_, ?_, ?_, ?_, ?_⟩
    · exact (hother pairIndex hpairNe).trans hp.2.2.1
    · intro j
      exact (hother _ (hscratchNe j)).trans (hp.2.2.2.1 j)
    · exact (Tape.ext houth houtc).trans hp.2.2.2.2.1
    · intro i
      by_cases hi : i = witness
      · subst i
        change (work' witness).cells 0 = Γ.start ∧
          ∀ j, 1 ≤ j → (work' witness).cells j ≠ Γ.start
        rw [hcells]
        exact hp.2.2.2.2.2.1 witness
      · rw [hother i hi]
        exact hp.2.2.2.2.2.1 i
    · intro i hi
      rw [hother i hi]
      exact hp.2.2.2.2.2.2 i hi
  have hrewind := rewindWorkTM_hoareTime_frame witness (bits.length + 1) hpreserve
  intro input work output hpre
  obtain ⟨final, steps, hsteps, hreach, hhalt, hpost⟩ := hrewind input work output (by
    refine ⟨(hpre.2.2.2.2.2 witness).1.1, (hpre.2.2.2.2.2 witness).1.2, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · rw [hpre.2.1]
      exact le_rfl
    · rw [hpre.1]
      exact Tape.init_ofBool_move_right_read_ne_start x
    · rw [hpre.2.2.2.2.1]
      exact Tape.init_ofBool_move_right_read_ne_start []
    · rw [hpre.2.2.2.2.1]
      exact le_rfl
    · intro i _
      exact ⟨(hpre.2.2.2.2.2 i).1.read_ne_start (hpre.2.2.2.2.2 i).2,
        (hpre.2.2.2.2.2 i).2⟩
    · refine ⟨hpre.1, ?_, hpre.2.2.1, hpre.2.2.2.1, hpre.2.2.2.2.1,
        fun i => (hpre.2.2.2.2.2 i).1, fun i _ => (hpre.2.2.2.2.2 i).2⟩
      rw [hpre.2.1]
      rfl)
  refine ⟨final, steps, hsteps, hreach, hhalt, hpost.2.1, ?_, hpost.2.2.2.1,
    hpost.2.2.2.2.1, hpost.2.2.2.2.2.1, ?_⟩
  · exact Tape.ext hpost.1 hpost.2.2.1
  · intro i
    refine ⟨hpost.2.2.2.2.2.2.1 i, ?_⟩
    by_cases hi : i = witness
    · subst i
      exact hpost.1.ge
    · exact hpost.2.2.2.2.2.2.2 i hi

/-- Rewind a generated witness, construct its paired verifier input, and verify it. -/
def certificateTailMachine {k : ℕ} (machine : TM k) (pre : ℕ)
    (witness : Fin (pre + (k + 1) + 0)) : NTM (pre + (k + 1) + 0) :=
  sequenceMachine (rewindWorkTM witness).toNTM (pairVerifierMachine machine pre witness)

/-- The complete post-guessing computation has the original verifier's exact output. -/
theorem certificateTail_hoareTime {k : ℕ} (machine : TM k) (pre : ℕ)
    (witness : Fin (pre + (k + 1) + 0)) (hwitness : witness.val < pre)
    {f : List Bool → List Bool} {time : ℕ → ℕ}
    (hcomp : machine.ComputesInTime f time) (x bits : List Bool) :
    (certificateTailMachine machine pre witness).HoareTime
      (GeneratedCertificateFrame pre witness x bits)
      (fun _ _ output => output.HasOutput (f (pair x bits)))
      (bits.length + 3 + 1 +
        (pairBuildTime x.length bits.length + 1 + time (pair x bits).length)) := by
  apply sequenceMachine_hoareTime (rewindWorkTM witness).toNTM
    (pairVerifierMachine machine pre witness)
    ((rewindWitness_hoareTime pre witness hwitness x bits).toNTM)
    (mid' := CertificateFrame pre witness x bits)
  · intro input work output hpost
    have hin : transitionInput input = input := transitionInput_eq_self (by
      rw [hpost.1]
      exact Tape.init_ofBool_move_right_read_ne_start x)
    have hwork : (fun i => transitionTape (work i)) = work := by
      funext i
      exact transitionTape_eq_self
        ((hpost.2.2.2.2.2 i).1.read_ne_start (hpost.2.2.2.2.2 i).2)
    have hout : transitionTape output = output := transitionTape_eq_self (by
      rw [hpost.2.2.2.2.1]
      exact Tape.init_ofBool_move_right_read_ne_start [])
    rw [hin, hwork, hout]
    exact hpost
  · exact pairVerifier_hoareTime machine pre witness hwitness hcomp x bits

end RelativizedClasses
