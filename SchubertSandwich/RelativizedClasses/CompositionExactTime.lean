import Complexitylib.Models.TuringMachine.Composition.Internal

/-! # Composition time with the intermediate word length

When the first machine prints a short result, the second machine only
pays for that result's length. In particular a polynomial-time
postprocessing step on logarithmically many bits need not cost a
polynomial in the first machine's full running time.
-/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Composition retains the exact intermediate length in the second time bound. -/
theorem composition_computesInTime_of_length
    {nf ng : ℕ} {first : TM nf} {last : TM ng} {f g : List Bool → List Bool}
    {clockF clockG combined : ℕ → ℕ}
    (hf : first.ComputesInTime f clockF) (hg : last.ComputesInTime g clockG)
    (hclock : ∀ x, 4 * clockF x.length + 11 + clockG (f x).length ≤ combined x.length) :
    (TM.compositionTM first last).ComputesInTime (g ∘ f) combined := by
  intro x
  obtain ⟨C, t, ht, hreach, hhalt, hraw, hhead, hvirtual, hscratch, hinputInv,
      hinputHead, hwork, houtput⟩ := compositionFirstTM_boundary_internal first ng hf x
  let boundaryInput := transitionInput C.input
  let boundaryWork : Fin (compositionTapeCount nf ng) → Tape :=
    fun i => transitionTape (C.work i)
  let boundaryOutput := transitionTape C.output
  have htail := compositionTailTM_hoareTime_internal (nf := nf)
    last hg (f x) (clockF x.length + 1)
  obtain ⟨D, u, hu, hreachTail, hhaltTail, houtTail⟩ :=
    htail boundaryInput boundaryWork boundaryOutput (by
      refine ⟨hraw, (hwork _).1, ?_, hvirtual, hscratch, houtput, hinputInv, hinputHead, ?_⟩
      · dsimp only [boundaryWork]
        omega
      · intro i
        exact hwork (compositionPrefixIdx nf ng i))
  let head := compositionFirstTM first ng
  let tail := compositionTailTM nf ng last
  let final := phase2Wrap head tail D
  refine ⟨final, t + 1 + u, ?_, ?_, ?_, ?_⟩
  · have hlength := hf.output_length_le x
    have hcoarse : t + 1 + u ≤ 4 * clockF x.length + 11 + clockG (f x).length := by omega
    exact hcoarse.trans (hclock x)
  · have hrun := seqTM_reachesIn_of_reachesIn head tail hreach hhalt hreachTail
    exact hrun
  · simpa only [compositionTM, head, tail, final] using
      (phase2Wrap_halted_iff head tail D).2 hhaltTail
  · simpa only [final, phase2Wrap, Function.comp_apply] using houtTail

end RelativizedClasses
