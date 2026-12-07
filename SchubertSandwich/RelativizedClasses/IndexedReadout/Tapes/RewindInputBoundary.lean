import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.RewindInputSpace
import SchubertSandwich.RelativizedClasses.IndexedReadout.Tapes.RegisterDiscipline

/-! # Return the real input head to cell one and preserve all work tapes -/

namespace RelativizedClasses

open Complexity Complexity.TM

/-- Rewinding the read-only input does not enlarge the work window. -/
theorem rewindInputTM_between {n : ℕ} (tapes : MachineTapes n) (inputLength space : ℕ)
    (pos : 1 ≤ space) (markers : tapes.Markers) (park : tapes.Parked)
    (fits : (tapes.atState (rewindInputTM (n := n)).qstart).WithinDecisionSpace inputLength space) :
    WorkspaceBetween (rewindInputTM (n := n)) tapes
      { tapes with input := ⟨1, tapes.input.cells⟩ } inputLength space := by
  let P := fun (input : Tape) (work : Fin n → Tape) (out : Tape) =>
    input.cells = tapes.input.cells ∧ work = tapes.work ∧ out = tapes.output
  have hoare := rewindInputTM_hoareTime_frame tapes.input.head (P := P)
    (fun _ _ _ _ _ _ h cells _ hw ho => ⟨cells.trans h.1, hw.trans h.2.1, ho.trans h.2.2⟩)
  obtain ⟨endCfg, time, _, trace, halted, head, cells, hw, ho⟩ := hoare tapes.input tapes.work
    tapes.output
    ⟨markers.1.1, markers.1.2, le_rfl, park.2.2.read_ne_start, park.2.2.1,
      fun j => ⟨(park.2.1 j).read_ne_start, (park.2.1 j).1⟩, rfl, rfl, rfl⟩
  refine ⟨?_, time, ?_⟩
  · exact (rewindInputTM_respectsWindow pos).keepsWindow _ rfl fits (markers.cfg _)
  · have endEq : endCfg = ({ tapes with input := ⟨1, tapes.input.cells⟩ } : MachineTapes n).atState
        rewindInputTM.qhalt :=
      Cfg.ext halted (Tape.ext head cells) hw ho
    exact endEq ▸ trace

end RelativizedClasses
