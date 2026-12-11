import SchubertSandwich.RelativizedClasses.SplitPairWork
import Complexitylib.Models.TuringMachine.Subroutines.RewindList

/-! # Preparing parked work tapes from a paired input -/

namespace RelativizedClasses

open Complexity Complexity.TM
open scoped Classical

/-- Park the heads, split the input, and rewind the two destination tapes. -/
def preparePairedWork {n : ℕ} (left right : Fin n) : TM n :=
  seqTM (seqTM skipTM (splitPairMachine left right)) (bigSeqTM ([left, right].map rewindWorkTM))

private theorem parked_blank_prefix : parkedBlank.HasBinaryPrefix [] := by
  refine ⟨rfl, fun _ h => by simp at h, fun i hi => ?_⟩
  simp [parkedBlank, Tape.move_cells, Tape.init]

private theorem positiveHead_of_not_start {t : Tape} (h : t.StartInvariant)
  (hr : t.read ≠ Γ.start) :
    1 ≤ t.head := by
  by_contra! hn
  have h0 : t.head = 0 := by omega
  apply hr
  change t.cells t.head = Γ.start
  rw [h0]
  exact h.1

/-- Paired input preparation leaves the two words at cell one and every
unrelated tape parked blank. -/
theorem preparePairedWork_run {n : ℕ} (left right : Fin n) (hne : left ≠ right) (x a : List Bool) :
    ∃ d t, t ≤ 4 * x.length + 3 * a.length + 16 ∧
      (preparePairedWork left right).reachesIn t ((preparePairedWork left right).initCfg
        (pair x a)) d ∧
      (preparePairedWork left right).halted d ∧ Parked d.input ∧ d.input.StartInvariant ∧
      d.output = parkedBlank ∧
      d.work left = (Tape.init (x.map Γ.ofBool)).move Dir3.right ∧
      d.work right = (Tape.init (a.map Γ.ofBool)).move Dir3.right ∧
      (∀ i, i ≠ left → i ≠ right → d.work i = parkedBlank) := by
  let x0 := Tape.init ((pair x a).map Γ.ofBool)
  let w0 : Fin n → Tape := fun _ => Tape.init []
  let o0 := Tape.init ([] : List Γ)
  let park := skipTM (n := n)
  let split := splitPairMachine left right
  let rewind := bigSeqTM ([left, right].map rewindWorkTM)
  let blank := parkedBlank
  have hsi : (Tape.init ([] : List Γ)).StartInvariant := Tape.StartInvariant.init_nil
  have hsiBlank : blank.StartInvariant := hsi.move _
  obtain ⟨p, t, ht, hrun, hh, hi, hw, ho⟩ :=
    parkAll_hoareTime x0 w0 o0 (Tape.StartInvariant.init_ofBool _) (fun _ => hsi) hsi
      x0 w0 o0 ⟨rfl, rfl, rfl⟩
  have hi₁ : p.input = x0.move Dir3.right := hi
  have hw₁ : ∀ i, p.work i = blank := hw
  have ho₁ : p.output = blank := ho
  have hinp : Parked p.input := by rw [hi₁]; exact parked_init_input _
  have hb : Parked blank := parked_init_input []
  obtain ⟨c, hc, hhalt, hleft, hright, hframe, hblank, hcout⟩ :=
    splitPairMachine_run left right hne x a (fun _ => blank) blank (fun _ => hb.read_ne_start)
      hb.read_ne_start parked_blank_prefix parked_blank_prefix
  have hstart :
      (⟨split.qstart, transitionInput p.input, fun i => transitionTape (p.work i),
        transitionTape p.output⟩ :
        Cfg n split.Q) = ⟨split.qstart, x0.move Dir3.right, fun _ => blank, blank⟩ := by
    refine Cfg.ext rfl ((transitionInput_eq_self hinp.read_ne_start).trans hi₁) ?_ ?_
    · funext i
      change transitionTape (p.work i) = blank
      rw [hw₁, transitionTape_eq_self hb.read_ne_start]
    · change transitionTape p.output = blank
      rw [ho₁, transitionTape_eq_self hb.read_ne_start]
  have hsplit := seqTM_reachesIn_of_reachesIn park split hrun hh (hstart.symm ▸ hc)
  have hSI := TM.startInvariant_reachesIn split hc
    ((Tape.StartInvariant.init_ofBool (pair x a)).move Dir3.right) (fun _ => hsiBlank) hsiBlank
  have hparkInput : Parked c.input :=
    ⟨positiveHead_of_not_start hSI.1 (by rw [hblank]; decide), hSI.1.2⟩
  have hparkWork (i : Fin n) : Parked (c.work i) := by
    by_cases hl : i = left
    · subst i
      exact ⟨by rw [hleft.1]; omega, hSI.2.1 left |>.2⟩
    · by_cases hr : i = right
      · subst i
        exact ⟨by rw [hright.1]; omega, hSI.2.1 right |>.2⟩
      · rw [hframe i hl hr]
        exact hb
  have hparkOut : Parked c.output := hcout.symm ▸ hb
  let B := x.length + a.length + 1
  have htargets : ∀ j, j ∈ [left, right] → (c.work j).cells 0 = Γ.start ∧ (c.work j).head ≤ B := by
    intro j hj
    have he : j = left ∨ j = right := by simpa using hj
    rcases he with he | he
    · rw [he]
      exact ⟨(hSI.2.1 left).1, by rw [hleft.1]; unfold B; omega⟩
    · rw [he]
      exact ⟨(hSI.2.1 right).1, by rw [hright.1]; unfold B; omega⟩
  have hr := rewindList_hoareTime [left, right] (by simp [hne]) B c.input c.work c.output
    hparkInput hparkOut hparkWork htargets
  obtain ⟨d, u, hu, hd, hh', hdi, hdo, hdone, hrest⟩ := hr c.input c.work c.output ⟨rfl, rfl, rfl⟩
  have hseam :
      (⟨rewind.qstart, transitionInput c.input, fun i => transitionTape (c.work i),
        transitionTape c.output⟩ :
          Cfg n rewind.Q) = ⟨rewind.qstart, c.input, c.work, c.output⟩ := by
    exact Cfg.ext rfl (transitionInput_eq_self hparkInput.read_ne_start)
      (funext fun i => transitionTape_eq_self (hparkWork i).read_ne_start)
      (transitionTape_eq_self hparkOut.read_ne_start)
  have hfinish := seqTM_reachesIn_of_reachesIn (seqTM park split) rewind hsplit
    (congrArg Sum.inr hhalt) (hseam.symm ▸ hd)
  let finish := phase2Wrap (seqTM park split) rewind d
  have heL : (c.work left).cells = (Tape.init (x.map Γ.ofBool)).cells :=
    hleft.cells_eq_init (hSI.2.1 left).1
  have heR : (c.work right).cells = (Tape.init (a.map Γ.ofBool)).cells :=
    hright.cells_eq_init (hSI.2.1 right).1
  refine ⟨finish, t + 1 + (2 * x.length + 2 + a.length + 1) + 1 + u, ?_, hfinish,
    congrArg Sum.inr hh', hdi.symm ▸ hparkInput, hdi.symm ▸ hSI.1, hdo.trans hcout, ?_, ?_, ?_⟩
  · change u ≤ 2 * (B + 3) + 1 at hu
    unfold B at hu
    omega
  · exact (hdone left (by simp)).trans (Tape.ext rfl heL)
  · exact (hdone right (by simp)).trans (Tape.ext rfl heR)
  · exact fun i hl hr => (hrest i (by simp [hl, hr])).trans (hframe i hl hr)

end RelativizedClasses
