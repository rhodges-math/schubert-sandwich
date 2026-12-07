import SchubertSandwich.RelativizedClasses.Lengths
import Complexitylib.Models.TuringMachine.Composition.Internal.FirstPhase
import Complexitylib.Models.TuringMachine.Subroutines.Internal
import Complexitylib.Models.TuringMachine.Subroutines.Counter

/-! # Deterministic setup for a bounded certificate computation

The budget computation writes its unary output to the composition raw-output
tape. The reserved second-machine block contains the witness, verifier work
tapes and paired input. Rewinding the budget and original input prepares the
bounded guessing phase without changing any of those fresh tapes.
-/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- The composition layout with one witness and the verifier's work block reserved. -/
abbrev certificateTapeCount (nf kv : ℕ) : ℕ := compositionTapeCount nf (kv + 1)

/-- The budget computation's redirected unary output is the certificate counter. -/
def certificateCounterIdx (nf kv : ℕ) : Fin (certificateTapeCount nf kv) :=
  compositionRawOutputIdx nf (kv + 1)

/-- The first reserved second-phase work tape holds the guessed witness. -/
def certificateWitnessIdx (nf kv : ℕ) : Fin (certificateTapeCount nf kv) :=
  compositionSecondWorkIdx nf (kv + 1) 0

/-- The remaining reserved work tapes belong to the deterministic verifier. -/
def certificateVerifierIdx (nf kv : ℕ) (j : Fin kv) : Fin (certificateTapeCount nf kv) :=
  compositionSecondWorkIdx nf (kv + 1) j.succ

/-- The last tape stores the paired input given to the verifier. -/
def certificatePairIdx (nf kv : ℕ) : Fin (certificateTapeCount nf kv) :=
  compositionVirtualInputIdx nf (kv + 1)

/-- The counter immediately follows the budget computation's work tapes. -/
@[simp] theorem certificateCounterIdx_val (nf kv : ℕ) :
    (certificateCounterIdx nf kv).val = nf := rfl

/-- The witness immediately follows the counter. -/
@[simp] theorem certificateWitnessIdx_val (nf kv : ℕ) :
    (certificateWitnessIdx nf kv).val = nf + 1 := by
  simp only [certificateWitnessIdx, compositionSecondWorkIdx_val, Fin.val_zero, add_zero]

/-- The verifier's indexed work block begins after the witness. -/
@[simp] theorem certificateVerifierIdx_val (nf kv : ℕ) (j : Fin kv) :
    (certificateVerifierIdx nf kv j).val = nf + 2 + j.val := by
  simp only [certificateVerifierIdx, compositionSecondWorkIdx_val, Fin.val_succ]
  omega

/-- The verifier's virtual input is the last physical work tape. -/
@[simp] theorem certificatePairIdx_val (nf kv : ℕ) :
    (certificatePairIdx nf kv).val = nf + kv + 2 := by
  simp only [certificatePairIdx, compositionVirtualInputIdx_val]
  omega

/-- The verifier's work and virtual-input block has the canonical placement size. -/
theorem certificateTapeCount_eq (nf kv : ℕ) :
    certificateTapeCount nf kv = (nf + 2) + (kv + 1) + 0 := by
  simp only [certificateTapeCount, compositionTapeCount]
  omega

/-- The unary counter and witness occupy distinct physical tapes. -/
theorem certificateCounterIdx_ne_witness (nf kv : ℕ) :
    certificateCounterIdx nf kv ≠ certificateWitnessIdx nf kv := by
  intro h
  have hv := congrArg Fin.val h
  simp only [certificateCounterIdx_val, certificateWitnessIdx_val] at hv
  omega

/-- Run the unary budget computation, rewind its counter, and rewind the original input. -/
def certificateSetupTM {nf : ℕ} (budget : TM nf) (kv : ℕ) :
    TM (certificateTapeCount nf kv) :=
  seqTM (compositionFirstTM budget (kv + 1))
    (seqTM (rewindWorkTM (certificateCounterIdx nf kv)) rewindInputTM)

/-- Three budget-time bounds and the two rewind/composition overheads suffice for setup. -/
noncomputable def certificateSetupTime (T : Polynomial ℕ) : Polynomial ℕ := 3 * T + 8

/-- The setup time bound is the explicit natural polynomial `3T + 8`. -/
theorem certificateSetupTime_eval (T : Polynomial ℕ) (m : ℕ) :
    (certificateSetupTime T).eval m = 3 * T.eval m + 8 := by
  simp [certificateSetupTime]

/-- The exact tape state required before the nondeterministic certificate choices. -/
structure CertificateReady (nf kv total : ℕ) (x : List Bool)
    (input : Tape) (work : Fin (certificateTapeCount nf kv) → Tape) (output : Tape) : Prop where
  /-- The original binary input is unchanged and parked immediately after its start marker. -/
  input_eq : input = (Tape.init (x.map Γ.ofBool)).move Dir3.right
  /-- The counter contains precisely the prescribed unary budget at head position one. -/
  counter : (work (certificateCounterIdx nf kv)).HasUnaryCounter total
  /-- The witness tape is empty and ready for its first guessed bit. -/
  witness_eq : work (certificateWitnessIdx nf kv) = (Tape.init []).move Dir3.right
  /-- All verifier work tapes remain fresh. -/
  verifier_eq : ∀ j, work (certificateVerifierIdx nf kv j) = (Tape.init []).move Dir3.right
  /-- The verifier's paired-input tape remains fresh. -/
  pair_eq : work (certificatePairIdx nf kv) = (Tape.init []).move Dir3.right
  /-- The output tape remains fresh. -/
  output_eq : output = (Tape.init []).move Dir3.right
  /-- Every work tape has a unique start marker and its head is beyond that marker. -/
  work_invariant : ∀ i, (work i).StartInvariant ∧ 1 ≤ (work i).head

private theorem unaryCounter_of_output {t : Tape} {total : ℕ} (hhead : t.head = 1)
    (hout : t.HasOutput (List.replicate total true)) : t.HasUnaryCounter total := by
  refine ⟨hhead, ?_, ?_⟩
  · intro i hi
    have hlen : i < (List.replicate total true).length := by simpa using hi
    calc
      t.cells (i + 1) = Γ.ofBool ((List.replicate total true)[i]'hlen) := hout.1 i hlen
      _ = Γ.ofBool true := congrArg Γ.ofBool (List.getElem_replicate hlen)
      _ = Γ.one := rfl
  · simpa using hout.2

private theorem certificate_rewind_ready (nf kv total B : ℕ) (x : List Bool)
    (input output : Tape) (work : Fin (certificateTapeCount nf kv) → Tape)
    (hinputCells : input.cells = (Tape.init (x.map Γ.ofBool)).cells)
    (hinputInv : input.StartInvariant) (hinputHead : 1 ≤ input.head)
    (hinputBound : input.head ≤ B)
    (hwork : ∀ i, (work i).StartInvariant ∧ 1 ≤ (work i).head)
    (hcounterBound : (work (certificateCounterIdx nf kv)).head ≤ B)
    (hcounterOutput : (work (certificateCounterIdx nf kv)).HasOutput (List.replicate total true))
    (hwitness : work (certificateWitnessIdx nf kv) = (Tape.init []).move Dir3.right)
    (hverifier : ∀ j, work (certificateVerifierIdx nf kv j) = (Tape.init []).move Dir3.right)
    (hpair : work (certificatePairIdx nf kv) = (Tape.init []).move Dir3.right)
    (houtput : output = (Tape.init []).move Dir3.right) :
    ∃ (C : Cfg (certificateTapeCount nf kv)
        (seqTM (rewindWorkTM (certificateCounterIdx nf kv)) rewindInputTM).Q) (t : ℕ),
      t ≤ 2 * B + 5 ∧
      (seqTM (rewindWorkTM (certificateCounterIdx nf kv)) rewindInputTM).reachesIn t
        { state := (seqTM (rewindWorkTM (certificateCounterIdx nf kv)) rewindInputTM).qstart,
          input := input, work := work, output := output } C ∧
      (seqTM (rewindWorkTM (certificateCounterIdx nf kv)) rewindInputTM).halted C ∧
      CertificateReady nf kv total x C.input C.work C.output := by
  let counter := certificateCounterIdx nf kv
  have houtInv : output.StartInvariant := by
    rw [houtput]
    exact Tape.StartInvariant.init_nil
  have houtHead : 1 ≤ output.head := by rw [houtput]; decide
  let P : TM.TapePred (certificateTapeCount nf kv) := fun inp W out =>
    inp = input ∧ out = output ∧ (W counter).cells = (work counter).cells ∧
      ∀ i, i ≠ counter → W i = work i
  have hrewind := rewindWorkTM_hoareTime_frame counter B (P := P) (by
    rintro inp W out inp' W' out' ⟨hI, hO, hC, hW⟩ hcells _ hothers hinp houtCells houtHead'
    refine ⟨hinp.trans hI, ?_, hcells.trans hC, ?_⟩
    · exact (Tape.ext houtHead' houtCells).trans hO
    · intro i hi
      exact (hothers i hi).trans (hW i hi))
  obtain ⟨C₁, t₁, ht₁, hr₁, hh₁, hhead₁, hI₁, hO₁, hC₁, hW₁⟩ :=
    hrewind input work output
      ⟨(hwork counter).1.1, (hwork counter).1.2, hcounterBound,
        hinputInv.read_ne_start hinputHead, houtInv.read_ne_start houtHead, houtHead,
        fun i _ => ⟨(hwork i).1.read_ne_start (hwork i).2, (hwork i).2⟩,
        rfl, rfl, rfl, fun _ _ => rfl⟩
  have hwork₁ : ∀ i, (C₁.work i).StartInvariant ∧ 1 ≤ (C₁.work i).head := by
    intro i
    by_cases hi : i = counter
    · subst i
      refine ⟨?_, by omega⟩
      simpa only [Tape.StartInvariant, hC₁] using (hwork counter).1
    · rw [hW₁ i hi]
      exact hwork i
  let Q : TM.TapePred (certificateTapeCount nf kv) := fun inp W out =>
    inp.cells = input.cells ∧ W = C₁.work ∧ out = output
  have hrewindInput := rewindInputTM_hoareTime_frame B (P := Q) (by
    rintro inp W out inp' W' out' ⟨hI, hW, hO⟩ hcells _ hwork' hout'
    exact ⟨hcells.trans hI, hwork'.trans hW, hout'.trans hO⟩)
  obtain ⟨C₂, t₂, ht₂, hr₂, hh₂, hhead₂, hI₂, hW₂, hO₂⟩ :=
    hrewindInput C₁.input C₁.work C₁.output (by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hI₁]
        exact hinputInv.1
      · rw [hI₁]
        exact hinputInv.2
      · rw [hI₁]
        exact hinputBound
      · rw [hO₁]
        exact houtInv.read_ne_start houtHead
      · rw [hO₁]
        exact houtHead
      · exact fun i => ⟨(hwork₁ i).1.read_ne_start (hwork₁ i).2, (hwork₁ i).2⟩
      · exact ⟨congrArg Tape.cells hI₁, rfl, hO₁⟩)
  have htrans := phaseTransition_eq_self_of_reads_ne_start
    (inp := C₁.input) (work := C₁.work) (out := C₁.output)
    (by rw [hI₁]; exact hinputInv.read_ne_start hinputHead)
    (fun i => (hwork₁ i).1.read_ne_start (hwork₁ i).2)
    (by rw [hO₁]; exact houtInv.read_ne_start houtHead)
  have hr₂' : rewindInputTM.reachesIn t₂
      { state := rewindInputTM.qstart, input := transitionInput C₁.input,
        work := fun i => transitionTape (C₁.work i), output := transitionTape C₁.output } C₂ := by
    simpa only [htrans.1, htrans.2.1, htrans.2.2] using hr₂
  refine ⟨phase2Wrap (rewindWorkTM counter) rewindInputTM C₂, t₁ + 1 + t₂,
    by omega, seqTM_reachesIn_of_reachesIn _ _ hr₁ hh₁ hr₂',
    (phase2Wrap_halted_iff _ _ _).mpr hh₂, ?_⟩
  change CertificateReady nf kv total x C₂.input C₂.work C₂.output
  have hcounterHead : (C₂.work counter).head = 1 := by rw [hW₂]; exact hhead₁
  have hcounterCells : (C₂.work counter).cells = (work counter).cells := by
    rw [hW₂]
    exact hC₁
  have hother (i : Fin (certificateTapeCount nf kv)) (hi : i ≠ counter) :
      C₂.work i = work i := by rw [hW₂]; exact hW₁ i hi
  refine ⟨?_, unaryCounter_of_output hcounterHead
    ((Tape.hasOutput_congr hcounterCells _).mpr hcounterOutput),
    ?_, ?_, ?_, hO₂.trans houtput, ?_⟩
  · apply Tape.ext
    · exact hhead₂
    · exact hI₂.trans hinputCells
  · exact (hother _ (certificateCounterIdx_ne_witness nf kv).symm).trans hwitness
  · intro j
    have hne : certificateVerifierIdx nf kv j ≠ counter := by
      intro heq
      have hv := congrArg Fin.val heq
      simp only [certificateVerifierIdx_val, certificateCounterIdx_val, counter] at hv
      omega
    exact (hother _ hne).trans (hverifier j)
  · have hne : certificatePairIdx nf kv ≠ counter := by
      intro heq
      have hv := congrArg Fin.val heq
      simp only [certificatePairIdx_val, certificateCounterIdx_val, counter] at hv
      omega
    exact (hother _ hne).trans hpair
  · rw [hW₂]
    exact hwork₁

/-- The deterministic polynomial-time setup preserves the input, constructs the
exact unary budget, and leaves every certificate/verifier tape freshly parked. -/
theorem certificateSetupTM_reaches {nf : ℕ} (budget : TM nf) (kv : ℕ)
    (p T : Polynomial ℕ)
    (hbudget : budget.ComputesInTime
      (fun x => List.replicate (p.eval x.length) true) T.eval) (x : List Bool) :
    ∃ (C : Cfg (certificateTapeCount nf kv) (certificateSetupTM budget kv).Q) (t : ℕ),
      t ≤ (certificateSetupTime T).eval x.length ∧
      (certificateSetupTM budget kv).reachesIn t ((certificateSetupTM budget kv).initCfg x) C ∧
      (certificateSetupTM budget kv).halted C ∧
      CertificateReady nf kv (p.eval x.length) x C.input C.work C.output := by
  obtain ⟨C₀, t₀, ht₀, hr₀, hh₀, hcounter, hcounterHead, hpair, hsecond,
    hinputInv, hinputHead, hwork, houtput⟩ :=
      compositionFirstTM_boundary_internal budget (kv + 1) hbudget x
  have hinputCells : (transitionInput C₀.input).cells =
      (Tape.init (x.map Γ.ofBool)).cells := by
    rw [transitionInput_cells]
    exact input_cells_eq_of_reachesIn hr₀
  have hinputBound : (transitionInput C₀.input).head ≤ T.eval x.length + 1 := by
    have hhead := (compositionFirstTM budget (kv + 1)).input_head_reachesIn_bound hr₀
    change C₀.input.head ≤ 0 + t₀ at hhead
    calc
      (transitionInput C₀.input).head ≤ C₀.input.head + 1 := Tape.head_move_le _ _
      _ ≤ T.eval x.length + 1 := by omega
  obtain ⟨C₁, t₁, ht₁, hr₁, hh₁, hready⟩ :=
    certificate_rewind_ready nf kv (p.eval x.length) (T.eval x.length + 1) x
      (transitionInput C₀.input) (transitionTape C₀.output)
      (fun i => transitionTape (C₀.work i)) hinputCells hinputInv hinputHead hinputBound
      hwork (by dsimp only [certificateCounterIdx]; omega) hcounter (hsecond 0)
      (fun j => hsecond j.succ) hpair houtput
  let first := compositionFirstTM budget (kv + 1)
  let tail := seqTM (rewindWorkTM (certificateCounterIdx nf kv)) rewindInputTM
  refine ⟨phase2Wrap first tail C₁, t₀ + 1 + t₁, ?_,
    seqTM_reachesIn_of_reachesIn first tail hr₀ hh₀ hr₁,
    (phase2Wrap_halted_iff first tail C₁).mpr hh₁, hready⟩
  rw [certificateSetupTime_eval]
  omega

end RelativizedClasses
