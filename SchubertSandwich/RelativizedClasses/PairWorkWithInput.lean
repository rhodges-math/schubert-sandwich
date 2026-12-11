import Complexitylib.Models.TuringMachine.Subroutines.PairEmit
import Complexitylib.Models.TuringMachine.Subroutines.RewindList

/-! # Pairing a result on any work tape with the unchanged real input -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Rewind the result and input, then emit their pair. -/
def pairWorkWithInputTM {n : ℕ} (source : Fin n) : TM n :=
  seqTM (seqTM (bigSeqTM ([source].map rewindWorkTM)) rewindInputTM) (pairInputWorkTM source)

/-- The result need only be delimited, so arbitrary trailing work data is harmless. -/
theorem pairWorkWithInputTM_hoareTime {n : ℕ} (source : Fin n) (first second : List Bool) (B : ℕ) :
    (pairWorkWithInputTM source).HoareTime
      (fun inp work out =>
        Parked inp ∧ inp.StartInvariant ∧ inp.head ≤ B ∧
        inp.cells = (Tape.init (second.map Γ.ofBool)).cells ∧
        (∀ i, Parked (work i) ∧ (work i).StartInvariant) ∧
        (work source).HasOutput first ∧ (work source).head ≤ B ∧ out = parkedBlank)
      (fun _ _ out => out.HasOutput (pair first second))
      (2 * B + pairInputWorkTime first second + 8) := by
  intro inp work out hpre
  obtain ⟨hi, hiSI, hiB, hiC, hw, hres, hB, ho⟩ := hpre
  let rewWork := bigSeqTM ([source].map rewindWorkTM)
  let rewInput := rewindInputTM (n := n)
  let emit := pairInputWorkTM source
  have hparkOut : Parked out := ho.symm ▸ parked_init_input []
  have htarget (i : Fin n) (h : i ∈ [source]) :
      (work i).cells 0 = Γ.start ∧ (work i).head ≤ B := by
    have he := List.mem_singleton.mp h
    subst i
    exact ⟨(hw source).2.1, hB⟩
  obtain ⟨a, t, ht, ha, hah, hai, hao, haw, hframe⟩ :=
    rewindList_hoareTime [source] (by simp) B inp work out hi hparkOut (fun i => (hw i).1) htarget
      inp work out ⟨rfl, rfl, rfl⟩
  have hsrc : a.work source = ⟨1, (work source).cells⟩ := haw _ (by simp)
  have hhead : (a.work source).head = 1 := congrArg Tape.head hsrc
  have hres' : (a.work source).HasOutput first :=
    (Tape.hasOutput_congr (congrArg Tape.cells hsrc) _).mpr hres
  have hwa (i : Fin n) : Parked (a.work i) ∧ (a.work i).StartInvariant := by
    by_cases h : i = source
    · subst i
      rw [hsrc]
      exact ⟨⟨le_rfl, (hw source).1.2⟩, (hw source).2⟩
    · rw [hframe i (by simp [h])]
      exact hw i
  have hao' : a.output = parkedBlank := hao.trans ho
  have hwaOut : Parked a.output := hao'.symm ▸ parked_init_input []
  let frame : Tape → (Fin n → Tape) → Tape → Prop := fun i w o =>
    i.cells = (Tape.init (second.map Γ.ofBool)).cells ∧
    w = a.work ∧ o = parkedBlank
  have hpreserve : ∀ (i : Tape) (w : Fin n → Tape) (o i' : Tape) (w' : Fin n → Tape) (o' : Tape),
      frame i w o → i'.cells = i.cells → i'.head = 1 → w' = w → o' = o → frame i' w' o' := by
    rintro i w o i' w' o' ⟨hc, rfl, rfl⟩ he _ rfl rfl
    exact ⟨he.trans hc, rfl, rfl⟩
  obtain ⟨b, u, hu, hb, hbh, hbi, hbf⟩ :=
    rewindInputTM_hoareTime_frame B (P := frame) hpreserve a.input a.work a.output
      ⟨by rw [hai]; exact hiSI.1, by rw [hai]; exact hiSI.2, hai.symm ▸ hiB,
        hwaOut.read_ne_start, hwaOut.1, fun i => ⟨(hwa i).1.read_ne_start, (hwa i).1.1⟩,
        by rw [hai]; exact ⟨hiC, rfl, hao'⟩⟩
  have hstart :
      (⟨rewInput.qstart, transitionInput a.input, fun i => transitionTape (a.work i),
        transitionTape a.output⟩ :
        Cfg n rewInput.Q) = ⟨rewInput.qstart, a.input, a.work, a.output⟩ :=
    Cfg.ext rfl (transitionInput_eq_self (hai.symm ▸ hi).read_ne_start)
      (funext fun i => transitionTape_eq_self (hwa i).1.read_ne_start)
      (transitionTape_eq_self hwaOut.read_ne_start)
  have hab := seqTM_reachesIn_of_reachesIn rewWork rewInput ha hah (hstart.symm ▸ hb)
  obtain ⟨hbc, hbw, hbo⟩ := hbf
  have hbx : b.input = (Tape.init (second.map Γ.ofBool)).move Dir3.right := Tape.ext hbi hbc
  have hxin : transitionInput b.input = (Tape.init (second.map Γ.ofBool)).move Dir3.right := by
    rw [hbx]
    exact transitionInput_eq_self (parked_init_input second).read_ne_start
  have hwork (i : Fin n) : transitionTape (b.work i) = a.work i := by
    rw [hbw]
    exact transitionTape_eq_self (hwa i).1.read_ne_start
  have hbo' : transitionTape b.output = parkedBlank := by
    rw [hbo]
    exact transitionTape_eq_self (t := parkedBlank) (parked_init_input []).read_ne_start
  obtain ⟨c, v, hv, hc, hch, hco⟩ :=
    pairInputWorkTM_hoareTime source first second (transitionInput b.input)
      (fun i => transitionTape (b.work i)) (transitionTape b.output)
      ⟨hxin, by change (transitionTape (b.work source)).head = 1; rw [hwork]; exact hhead,
        by change (transitionTape (b.work source)).HasOutput first; rwa [hwork],
        fun i => by
          change (transitionTape (b.work i)).StartInvariant ∧ 1 ≤ (transitionTape (b.work i)).head
          rw [hwork]
          exact ⟨(hwa i).2, (hwa i).1.1⟩, hbo'⟩
  have hrun := seqTM_reachesIn_of_reachesIn (seqTM rewWork rewInput) emit hab
    (congrArg Sum.inr hbh) hc
  refine ⟨phase2Wrap (seqTM rewWork rewInput) emit c, t + 1 + u + 1 + v, ?_, hrun,
    congrArg Sum.inr hch, hco⟩
  change t ≤ 1 * (B + 3) + 1 at ht
  omega

end RelativizedClasses
