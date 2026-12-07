import SchubertSandwich.RelativizedClasses.GuessTrace
import SchubertSandwich.RelativizedClasses.CertificateTail

/-!
# Bounded choices in the verifier layout

The unary counter controls the number of choices while the remaining verifier tapes stay fresh.
The resulting witness is the exact finite choice prefix and is ready for rewinding and verification.
-/

namespace RelativizedClasses

open Complexity
open Complexity.TM

/-- A fresh certificate-verifier layout together with the prescribed unary guessing counter. -/
def GuessingFrame {k : ℕ} (pre : ℕ) (counter witness : Fin (pre + (k + 1) + 0))
    (total : ℕ) (x : List Bool) (input : Tape)
    (work : Fin (pre + (k + 1) + 0) → Tape) (output : Tape) : Prop :=
  (work counter).HasUnaryCounter total ∧
    GeneratedCertificateFrame pre witness x [] input work output

/-- The guessing phase halts with precisely its choice prefix and an undisturbed verifier block. -/
theorem guessCertificate_run {k : ℕ} (pre : ℕ)
    (counter witness : Fin (pre + (k + 1) + 0)) (hne : counter ≠ witness)
    (hcounter : counter.val < pre) (hwitness : witness.val < pre)
    (total : ℕ) (x : List Bool) (choices : ℕ → Bool)
    (input : Tape) (work : Fin (pre + (k + 1) + 0) → Tape) (output : Tape)
    (hpre : GuessingFrame pre counter witness total x input work output) :
    let final := (guessMachine counter witness).trace (total + 1) (fun i => choices i.val)
      { state := false, input := input, work := work, output := output }
    (guessMachine counter witness).halted final ∧
      GeneratedCertificateFrame pre witness x (choicePrefix choices total)
        final.input final.work final.output := by
  have hin : input.read ≠ Γ.start := by
    rw [hpre.2.1]
    exact Tape.init_ofBool_move_right_read_ne_start x
  have hout : output.read ≠ Γ.start := by
    rw [hpre.2.2.2.2.2.1]
    exact Tape.init_ofBool_move_right_read_ne_start []
  have hwork : ∀ i, i ≠ counter → i ≠ witness → (work i).read ≠ Γ.start := by
    intro i _ _
    exact (hpre.2.2.2.2.2.2 i).1.read_ne_start (hpre.2.2.2.2.2.2 i).2
  have hp := guessMachine_prefix counter witness hne total choices input output work
    hpre.1 hpre.2.2.1 hin hout hwork total le_rfl
  have hrun := guessMachine_run counter witness hne total choices input output work
    hpre.1 hpre.2.2.1 hin hout hwork
  dsimp only
  rw [hrun]
  refine ⟨rfl, hp.input_eq.trans hpre.2.1, hp.witness_eq, ?_, ?_,
    hp.output_eq.trans hpre.2.2.2.2.2.1, ?_⟩
  · have hpc : placeWorkIdx pre 0 (Fin.last k) ≠ counter := by
      intro heq
      have hv := congrArg Fin.val heq
      simp only [placeWorkIdx, Fin.val_last] at hv
      omega
    have hpw : placeWorkIdx pre 0 (Fin.last k) ≠ witness := by
      intro heq
      have hv := congrArg Fin.val heq
      simp only [placeWorkIdx, Fin.val_last] at hv
      omega
    exact (hp.other_eq _ hpc hpw).trans hpre.2.2.2.1
  · intro j
    have hjc : placeWorkIdx pre 0 j.castSucc ≠ counter := by
      intro heq
      have hv := congrArg Fin.val heq
      simp only [placeWorkIdx, Fin.val_castSucc] at hv
      omega
    have hjw : placeWorkIdx pre 0 j.castSucc ≠ witness := by
      intro heq
      have hv := congrArg Fin.val heq
      simp only [placeWorkIdx, Fin.val_castSucc] at hv
      omega
    exact (hp.other_eq _ hjc hjw).trans (hpre.2.2.2.2.1 j)
  · intro i
    have hinv := (guessMachine counter witness).trace_startInvariant total
      (fun i => choices i.val)
      { state := false, input := input, work := work, output := output }
      (hpre.2.1 ▸ (Tape.StartInvariant.init_ofBool x).move .right)
      (fun i => (hpre.2.2.2.2.2.2 i).1)
      (hpre.2.2.2.2.2.1 ▸ Tape.StartInvariant.init_nil.move .right)
    refine ⟨hinv.2.1 i, ?_⟩
    by_cases hc : i = counter
    · subst i
      rw [hp.counter_shape.2.1]
      omega
    · by_cases hw : i = witness
      · subst i
        rw [hp.witness_eq]
        exact Nat.succ_le_succ (Nat.zero_le _)
      · rw [hp.other_eq i hc hw]
        exact (hpre.2.2.2.2.2.2 i).2

/-- A generated certificate layout is unchanged by the ordinary phase-boundary operations. -/
theorem GeneratedCertificateFrame.boundary {k : ℕ} {pre : ℕ}
    {witness : Fin (pre + (k + 1) + 0)} {x bits : List Bool}
    {input output : Tape} {work : Fin (pre + (k + 1) + 0) → Tape}
    (h : GeneratedCertificateFrame pre witness x bits input work output) :
    GeneratedCertificateFrame pre witness x bits (transitionInput input)
      (fun i => transitionTape (work i)) (transitionTape output) := by
  have hin : transitionInput input = input := transitionInput_eq_self (by
    rw [h.1]
    exact Tape.init_ofBool_move_right_read_ne_start x)
  have hwork : (fun i => transitionTape (work i)) = work := by
    funext i
    exact transitionTape_eq_self ((h.2.2.2.2.2 i).1.read_ne_start (h.2.2.2.2.2 i).2)
  have hout : transitionTape output = output := transitionTape_eq_self (by
    rw [h.2.2.2.2.1]
    exact Tape.init_ofBool_move_right_read_ne_start [])
  rw [hin, hwork, hout]
  exact h

end RelativizedClasses
