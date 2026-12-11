import SchubertSandwich.RelativizedClasses.WorkToOutput
import Complexitylib.Models.TuringMachine.Subroutines.RewindList

/-! # Finishing a computation whose result is on a work tape -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Park the work tapes, rewind the result, and print it on the real output. -/
def finishWorkWord {n : ℕ} (source : Fin n) : TM n :=
  seqTM (seqTM skipTM (bigSeqTM ([source].map rewindWorkTM))) (copyWorkToOutputTM source)

/-- The time consists of rewinding the old work head and one pass over the result. -/
theorem finishWorkWord_hoareTime {n : ℕ} (source : Fin n) (word : List Bool) (B : ℕ) :
    (finishWorkWord source).HoareTime
      (fun inp work out =>
        inp.StartInvariant ∧ (∀ i, (work i).StartInvariant) ∧ out = parkedBlank ∧
        (work source).HasOutput word ∧ (work source).head ≤ B)
      (fun _ _ out => out.HasOutput word)
      (max B 1 + word.length + 9) := by
  intro inp work out hpre
  obtain ⟨hi, hw, hout, hres, hb⟩ := hpre
  let park := skipTM (n := n)
  let rewind := bigSeqTM ([source].map rewindWorkTM)
  let emit := copyWorkToOutputTM source
  have hSIout : out.StartInvariant := by rw [hout]; exact Tape.StartInvariant.init_nil.move _
  obtain ⟨a, t, ht, ha, hh, hai, haw, hao⟩ :=
    parkAll_hoareTime inp work out hi hw hSIout inp work out ⟨rfl, rfl, rfl⟩
  have haiP : Parked a.input := by
    rw [hai]
    exact ⟨le_max_right _ _, hi.2⟩
  have hawP (i : Fin n) : Parked (a.work i) := by
    rw [haw]
    exact ⟨le_max_right _ _, (hw i).2⟩
  have hao' : a.output = parkedBlank := by rw [hao, hout]; rfl
  have haoP : Parked a.output := hao'.symm ▸ (parked_init_input [])
  have haW (i : Fin n) (h : i ∈ [source]) :
      (a.work i).cells 0 = Γ.start ∧ (a.work i).head ≤ max B 1 := by
    have he : i = source := List.mem_singleton.mp h
    subst i
    rw [haw]
    exact ⟨(hw source).1, max_le_max_right _ hb⟩
  have haStart :
      (⟨rewind.qstart, transitionInput a.input, fun i => transitionTape (a.work i),
        transitionTape a.output⟩ :
        Cfg n rewind.Q) = ⟨rewind.qstart, a.input, a.work, a.output⟩ :=
    Cfg.ext rfl (transitionInput_eq_self haiP.read_ne_start)
      (funext fun i => transitionTape_eq_self (hawP i).read_ne_start)
      (transitionTape_eq_self haoP.read_ne_start)
  obtain ⟨b, u, hu, hr, hhalt, hbi, hbo, htarget, hframe⟩ :=
    rewindList_hoareTime [source] (by simp) (max B 1) a.input a.work a.output haiP haoP hawP haW
      a.input a.work a.output ⟨rfl, rfl, rfl⟩
  have hab := seqTM_reachesIn_of_reachesIn park rewind ha hh (haStart.symm ▸ hr)
  have hbf : b.work source = ⟨1, (a.work source).cells⟩ := htarget _ (by simp)
  have hbr : (b.work source).HasOutput word := by
    have he : (b.work source).cells = (work source).cells := by rw [hbf, haw]
    exact (Tape.hasOutput_congr he _).mpr hres
  have hbrP : Parked (b.work source) := by
    rw [hbf]
    exact ⟨le_rfl, (hawP source).2⟩
  have hbow : transitionTape b.output = parkedBlank := by
    rw [hbo, hao']
    exact transitionTape_eq_self (t := parkedBlank) (parked_init_input []).read_ne_start
  have hbsource : transitionTape (b.work source) = b.work source :=
    transitionTape_eq_self hbrP.read_ne_start
  obtain ⟨c, s, hs, hc, hd, hres'⟩ := copyWorkToOutputTM_hoareTime source word
    (transitionInput b.input) (fun i => transitionTape (b.work i)) (transitionTape b.output)
    ⟨by change (transitionTape (b.work source)).head = 1; rw [hbsource, hbf],
      by change (transitionTape (b.work source)).HasOutput word; rwa [hbsource], hbow⟩
  have hrun := seqTM_reachesIn_of_reachesIn (seqTM park rewind) emit hab (congrArg Sum.inr hhalt) hc
  refine ⟨phase2Wrap (seqTM park rewind) emit c, t + 1 + u + 1 + s, ?_, hrun,
    congrArg Sum.inr hd, hres'⟩
  change u ≤ 1 * (max B 1 + 3) + 1 at hu
  omega

end RelativizedClasses
