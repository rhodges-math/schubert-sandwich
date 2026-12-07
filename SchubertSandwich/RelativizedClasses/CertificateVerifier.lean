import Complexitylib.Models.TuringMachine.Frame
import Complexitylib.Models.TuringMachine.Combinators.RetargetCompute
import Complexitylib.Models.TuringMachine.Subroutines.PairBuild
import SchubertSandwich.RelativizedClasses.NondeterministicHoare

/-!
# Verification from a saved paired input

A deterministic verifier reads a paired input saved on the last tape of its scratch block.
Placing that block preserves every already-started tape outside it.
-/

namespace RelativizedClasses

open Complexity
open Complexity.TM

/-- The saved input and fresh scratch block needed by a placed verifier. -/
def VerifierSavedFrame {k : ℕ} (machine : TM k) (pre : ℕ) (bits : List Bool)
    (input : Tape) (work : Fin (pre + (k + 1) + 0) → Tape) (output : Tape) : Prop :=
  (∀ i, work (placeWorkIdx pre 0 i) =
    (retargetInputStartedCfg machine bits input).work i) ∧
  output = (Tape.init []).move .right ∧
  ∀ i, ¬placeWorkInMiddle pre (k + 1) i →
    (work i).StartInvariant ∧ 1 ≤ (work i).head

/-- A placed verifier consumes the exact saved-input tape layout with its original time bound. -/
theorem placedVerifier_hoareTime {k : ℕ} (machine : TM k) (pre : ℕ)
    {f : List Bool → List Bool} {time : ℕ → ℕ}
    (hcomp : machine.ComputesInTime f time) (bits : List Bool) :
    (placeWorkTM pre 0 (retargetInputStarted machine)).HoareTime
      (VerifierSavedFrame machine pre bits)
      (fun _ _ output => output.HasOutput (f bits)) (time bits.length) := by
  intro input work output hpre
  have hframe := placeWorkTM_hoareTime_frame (pre := pre) (post := 0)
    (retargetInputStarted machine) (retargetInputStarted_hoareTime machine hcomp bits)
    work (fun i hi => (hpre.2.2 i hi).1) (fun i hi => (hpre.2.2 i hi).2)
  obtain ⟨final, steps, hsteps, hreach, hhalt, hpost⟩ :=
    hframe input work output ⟨⟨funext hpre.1, hpre.2.1⟩, fun _ _ => rfl⟩
  exact ⟨final, steps, hsteps, hreach, hhalt, hpost.1⟩

/-- Pair the original input with the witness and run the saved-input verifier. -/
def pairVerifierMachine {k : ℕ} (machine : TM k) (pre : ℕ)
    (witness : Fin (pre + (k + 1) + 0)) : NTM (pre + (k + 1) + 0) :=
  sequenceMachine
    (pairBuildTM witness (placeWorkIdx pre 0 (Fin.last k))).toNTM
    (placeWorkTM pre 0 (retargetInputStarted machine)).toNTM

/-- Original input, positioned witness, and fresh verifier tapes before pair construction. -/
def CertificateFrame {k : ℕ} (pre : ℕ) (witness : Fin (pre + (k + 1) + 0))
    (x bits : List Bool) (input : Tape) (work : Fin (pre + (k + 1) + 0) → Tape)
    (output : Tape) : Prop :=
  input = (Tape.init (x.map Γ.ofBool)).move .right ∧
  work witness = (Tape.init (bits.map Γ.ofBool)).move .right ∧
  work (placeWorkIdx pre 0 (Fin.last k)) = (Tape.init []).move .right ∧
  (∀ j : Fin k, work (placeWorkIdx pre 0 j.castSucc) = (Tape.init []).move .right) ∧
  output = (Tape.init []).move .right ∧
  ∀ i, (work i).StartInvariant ∧ 1 ≤ (work i).head

/-- Pair construction and verification preserve the exact ordinary verifier output on every path. -/
theorem pairVerifier_hoareTime {k : ℕ} (machine : TM k) (pre : ℕ)
    (witness : Fin (pre + (k + 1) + 0)) (hwitness : witness.val < pre)
    {f : List Bool → List Bool} {time : ℕ → ℕ}
    (hcomp : machine.ComputesInTime f time) (x bits : List Bool) :
    (pairVerifierMachine machine pre witness).HoareTime
      (CertificateFrame pre witness x bits)
      (fun _ _ output => output.HasOutput (f (pair x bits)))
      (pairBuildTime x.length bits.length + 1 + time (pair x bits).length) := by
  let pairIndex := placeWorkIdx pre 0 (Fin.last k)
  have hne : witness ≠ pairIndex := by
    intro heq
    have hv := congrArg Fin.val heq
    simp only [pairIndex, placeWorkIdx, Fin.val_last] at hv
    omega
  let pairPost : Complexity.TapePred (pre + (k + 1) + 0) := fun _ work output =>
    work pairIndex = (Tape.init ((pair x bits).map Γ.ofBool)).move .right ∧
    output = (Tape.init []).move .right ∧
    (∀ j : Fin k, work (placeWorkIdx pre 0 j.castSucc) = (Tape.init []).move .right) ∧
    ∀ i, (work i).StartInvariant
  apply sequenceMachine_hoareTime
    (pairBuildTM witness pairIndex).toNTM
    (placeWorkTM pre 0 (retargetInputStarted machine)).toNTM
    (mid := pairPost) (mid' := VerifierSavedFrame machine pre (pair x bits))
  · intro input work output hpre choices
    have hrun := (pairBuildTM_toNTM_hoareTime_all_started_initTape_move_right
      witness pairIndex hne x bits) input work output
        ⟨hpre.1, hpre.2.1, hpre.2.2.1⟩ choices
    refine ⟨hrun.1, hrun.2, ?_, ?_, ?_⟩
    · have hread : output.read ≠ Γ.start := by
        rw [hpre.2.2.2.2.1]
        exact Tape.init_ofBool_move_right_read_ne_start []
      exact (pairBuildTM_trace_preserves_output witness pairIndex _ choices
        { state := (pairBuildTM witness pairIndex).qstart,
          input := input, work := work, output := output } hread).trans hpre.2.2.2.2.1
    · intro j
      have hjw : placeWorkIdx pre 0 j.castSucc ≠ witness := by
        intro heq
        have hv := congrArg Fin.val heq
        simp only [placeWorkIdx, Fin.val_castSucc] at hv
        omega
      have hjp : placeWorkIdx pre 0 j.castSucc ≠ pairIndex := by
        intro heq
        have hv := congrArg Fin.val heq
        simp only [pairIndex, placeWorkIdx, Fin.val_castSucc, Fin.val_last] at hv
        omega
      have hread : (work (placeWorkIdx pre 0 j.castSucc)).read ≠ Γ.start := by
        rw [hpre.2.2.2.1 j]
        exact Tape.init_ofBool_move_right_read_ne_start []
      exact (pairBuildTM_trace_preserves_other_work witness pairIndex _ _ choices
        { state := (pairBuildTM witness pairIndex).qstart,
          input := input, work := work, output := output } hjw hjp hread).trans
        (hpre.2.2.2.1 j)
    · have hinv := (pairBuildTM witness pairIndex).toNTM.trace_startInvariant
        (pairBuildTime x.length bits.length) choices
        { state := (pairBuildTM witness pairIndex).qstart,
          input := input, work := work, output := output }
        (hpre.1 ▸ (Tape.StartInvariant.init_ofBool x).move .right)
        (fun i => (hpre.2.2.2.2.2 i).1)
        (hpre.2.2.2.2.1 ▸ Tape.StartInvariant.init_nil.move .right)
      exact hinv.2.1
  · intro input work output hpost
    refine ⟨?_, ?_, ?_⟩
    · intro i
      change transitionTape (work (placeWorkIdx pre 0 i)) =
        (retargetInputStartedCfg machine (pair x bits) (transitionInput input)).work i
      by_cases hi : i.val < k
      · have hidx : i = (⟨i.val, hi⟩ : Fin k).castSucc := by
          apply Fin.ext
          rfl
        rw [retargetInputStartedCfg_work_lt machine (pair x bits) _ i hi, hidx,
          hpost.2.2.1 ⟨i.val, hi⟩]
        exact transitionTape_eq_self (Tape.init_ofBool_move_right_read_ne_start [])
      · have hidx : i = Fin.last k := by apply Fin.ext; simp only [Fin.val_last]; omega
        subst i
        simp only [retargetInputStartedCfg, Fin.val_last, Nat.lt_irrefl, ↓reduceIte]
        change transitionTape (work pairIndex) =
          (Tape.init ((pair x bits).map Γ.ofBool)).move .right
        rw [hpost.1]
        exact transitionTape_eq_self (Tape.init_ofBool_move_right_read_ne_start (pair x bits))
    · rw [hpost.2.1]
      exact transitionTape_eq_self (Tape.init_ofBool_move_right_read_ne_start [])
    · intro i _
      exact ⟨(hpost.2.2.2 i).writeAndMove _ _,
        one_le_head_transitionTape _ (hpost.2.2.2 i).1⟩
  · exact (placedVerifier_hoareTime machine pre hcomp (pair x bits)).toNTM

end RelativizedClasses
