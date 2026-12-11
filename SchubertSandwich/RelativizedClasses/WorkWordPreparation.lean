import Complexitylib.Models.TuringMachine.Subroutines.CopyWorkOutput
import Complexitylib.Models.TuringMachine.Subroutines.RewindList

/-! # Preparing a word stored on a work tape -/

namespace RelativizedClasses

open Complexity Complexity.TM

private theorem blank_parked : Parked parkedBlank := parked_init_input []

private abbrev rewindOne {n : ℕ} (i : Fin n) : TM n :=
  bigSeqTM ([i].map rewindWorkTM)

/-- Copy a printed word to a fresh work tape and rewind it. -/
abbrev prepareWorkWord {n : ℕ} (src dst : Fin n) : TM n :=
  seqTM (rewindOne src) (seqTM (copyWorkToWorkTM src dst) (rewindOne dst))

/-- Preparing a work word preserves the input, output and other work tapes. -/
theorem prepareWorkWord_run {n : ℕ} (src dst : Fin n) (hne : src ≠ dst)
    (input : Tape) (work : Fin n → Tape) (word : List Bool) (B : ℕ)
    (hi : Parked input) (hw : ∀ i, (work i).StartInvariant ∧ 1 ≤ (work i).head)
    (hsrc : (work src).HasOutput word) (hB : (work src).head ≤ B)
    (hdst : work dst = parkedBlank) :
    ∃ c t, t ≤ B + 2 * word.length + 12 ∧
      (prepareWorkWord src dst).reachesIn t
        ⟨(prepareWorkWord src dst).qstart, input, work, parkedBlank⟩ c ∧
      (prepareWorkWord src dst).halted c ∧ c.input = input ∧ c.output = parkedBlank ∧
      c.work dst = (Tape.init (word.map Γ.ofBool)).move .right ∧
      (∀ i, i ≠ src → i ≠ dst → c.work i = work i) ∧
      (∀ i, (c.work i).StartInvariant ∧ 1 ≤ (c.work i).head) := by
  have hpw (i : Fin n) : Parked (work i) := ⟨(hw i).2, (hw i).1.2⟩
  have hs (i : Fin n) (h : i ∈ [src]) : (work i).cells 0 = Γ.start ∧ (work i).head ≤ B := by
    rw [List.mem_singleton.mp h]
    exact ⟨(hw src).1.1, hB⟩
  obtain ⟨a, ta, hta, ha, hha, hai, hao, has, haf⟩ :=
    rewindList_hoareTime [src] (by simp) B input work parkedBlank hi blank_parked hpw hs
      input work parkedBlank ⟨rfl, rfl, rfl⟩
  have hta' : ta ≤ B + 4 := by simpa using hta
  let source : Tape := ⟨1, (work src).cells⟩
  have has' : a.work src = source := has src (by simp)
  have haf' (i : Fin n) (h : i ≠ src) : a.work i = work i := haf i (by simpa using h)
  have hsource : source.StartInvariant := (hw src).1
  have hsourceP : Parked source := ⟨le_rfl, hsource.2⟩
  have hap (i : Fin n) : Parked (a.work i) := by
    by_cases h : i = src
    · rw [h, has']; exact hsourceP
    · rw [haf' i h]; exact hpw i
  have haiP : Parked a.input := hai.symm ▸ hi
  have haoP : Parked a.output := hao.symm ▸ blank_parked
  have haseam : (⟨(copyWorkToWorkTM src dst).qstart, transitionInput a.input,
      fun i => transitionTape (a.work i), transitionTape a.output⟩ :
        Cfg n (copyWorkToWorkTM src dst).Q) =
      ⟨(copyWorkToWorkTM src dst).qstart, a.input, a.work, a.output⟩ :=
    Cfg.ext rfl haiP.transitionInput_eq_self
      (funext fun i => (hap i).transitionTape_eq_self)
      haoP.transitionTape_eq_self
  let Frame : TM.TapePred n := fun inp w out =>
    inp = input ∧ out = parkedBlank ∧ ∀ i, i ≠ src → i ≠ dst → w i = work i
  have hcopy := copyWorkToWorkTM_hoareTime_frame_of_hasOutput src dst hne word source
    (P := Frame) (by
      intro _ _ _ _ _ _ hf _ _ _ _ _ hinput houtput hwork
      exact ⟨hinput.trans hf.1, houtput.trans hf.2.1,
        fun i hs hd => (hwork i hs hd).trans (hf.2.2 i hs hd)⟩)
  obtain ⟨b, tb, htb, hb, hhb, hbs, hbsh, _, hbp, hb0, hbi, hbo, hbf⟩ :=
    hcopy a.input a.work a.output ⟨has', rfl, (Tape.hasOutput_congr rfl _).mpr hsrc,
      (haf' dst hne.symm).trans hdst, haiP.read_ne_start, haoP.read_ne_start,
      haoP.1, fun i _ _ => ⟨(hap i).read_ne_start, (hap i).1⟩,
      hai, hao, fun i hs _ => haf' i hs⟩
  have hbCells : (b.work dst).cells = (Tape.init (word.map Γ.ofBool)).cells := hbp.cells_eq_init hb0
  have hbSI (i : Fin n) : (b.work i).StartInvariant ∧ 1 ≤ (b.work i).head := by
    by_cases hs : i = src
    · subst i
      exact ⟨by simpa only [Tape.StartInvariant, hbs] using hsource, by omega⟩
    by_cases hd : i = dst
    · subst i
      exact ⟨by
        simpa only [Tape.StartInvariant, hbCells] using Tape.StartInvariant.init_ofBool word,
        by rw [hbp.1]; omega⟩
    rw [hbf i hs hd]
    exact hw i
  have hbpw (i : Fin n) : Parked (b.work i) := ⟨(hbSI i).2, (hbSI i).1.2⟩
  have hd (i : Fin n) (h : i ∈ [dst]) :
      (b.work i).cells 0 = Γ.start ∧ (b.work i).head ≤ word.length + 1 := by
    rw [List.mem_singleton.mp h]
    exact ⟨hb0, hbp.1.le⟩
  have hbiP : Parked b.input := hbi.symm ▸ hi
  have hboP : Parked b.output := hbo.symm ▸ blank_parked
  obtain ⟨c, tc, htc, hc, hhc, hci, hco, hcd, hcf⟩ :=
    rewindList_hoareTime [dst] (by simp) (word.length + 1) b.input b.work b.output
      hbiP hboP hbpw hd b.input b.work b.output ⟨rfl, rfl, rfl⟩
  have htc' : tc ≤ word.length + 5 := by simpa using htc
  have hbseam : (⟨(rewindOne dst).qstart, transitionInput b.input,
      fun i => transitionTape (b.work i), transitionTape b.output⟩ : Cfg n (rewindOne dst).Q) =
      ⟨(rewindOne dst).qstart, b.input, b.work, b.output⟩ :=
    Cfg.ext rfl hbiP.transitionInput_eq_self
      (funext fun i => (hbpw i).transitionTape_eq_self)
      hboP.transitionTape_eq_self
  rw [← hbseam] at hc
  have hsecond := seqTM_reachesIn_of_reachesIn (copyWorkToWorkTM src dst) (rewindOne dst) hb hhb hc
  have ha' : (⟨(seqTM (copyWorkToWorkTM src dst) (rewindOne dst)).qstart,
      transitionInput a.input, fun i => transitionTape (a.work i), transitionTape a.output⟩ :
      Cfg n (seqTM (copyWorkToWorkTM src dst) (rewindOne dst)).Q) =
      phase1Wrap (copyWorkToWorkTM src dst) (rewindOne dst)
        ⟨(copyWorkToWorkTM src dst).qstart, a.input, a.work, a.output⟩ := by
    exact congrArg (phase1Wrap (copyWorkToWorkTM src dst) (rewindOne dst)) haseam
  rw [← ha'] at hsecond
  have hrun := seqTM_reachesIn_of_reachesIn (rewindOne src)
    (seqTM (copyWorkToWorkTM src dst) (rewindOne dst)) ha hha hsecond
  have hword : c.work dst = (Tape.init (word.map Γ.ofBool)).move .right := by
    rw [hcd dst (by simp), hbCells]
    rfl
  have hhalt := (phase2Wrap_halted_iff (rewindOne src) _ _).mpr
    ((phase2Wrap_halted_iff (copyWorkToWorkTM src dst) (rewindOne dst) _).mpr hhc)
  refine ⟨_, _, by omega, hrun, hhalt, hci.trans hbi, hco.trans hbo, hword, ?_, ?_⟩
  · intro i hs hd
    exact (hcf i (by simpa using hd)).trans (hbf i hs hd)
  · intro i
    change (c.work i).StartInvariant ∧ 1 ≤ (c.work i).head
    by_cases h : i = dst
    · rw [h, hword]
      exact ⟨(Tape.StartInvariant.init_ofBool _).move _, le_rfl⟩
    rw [hcf i (by simpa using h)]
    exact hbSI i

end RelativizedClasses
