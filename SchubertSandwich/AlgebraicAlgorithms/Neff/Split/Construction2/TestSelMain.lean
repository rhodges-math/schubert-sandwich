import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelAsm.Main
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelLine.Main
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelPass.Main
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction.TestSelCandMain

/-! # Tests selection: `NeffSelectionTests` from the Sturm core

The line gadgets (`TestSelLine*`) come from the Sturm core; the pass block (`TestSelPass*`) from the
line gadgets; the candidate bank (`TestSelCand*`) is unconditional; the assembly
(`TestSelAsm*`) puts the candidate bank and `2 ^ (3 q + 5)` parallel option arms in front of the
first-slot selection.
-/

namespace RelativizedClasses

/-- A uniform Sturm core supplies the two contour line tests used by split selection. -/
theorem neffSelectionTests_of_sturmCore (h : NeffSturmCore) : NeffSelectionTests := by
  obtain ⟨_, _, _, _, hcore, hb⟩ := h
  exact neffSelectionTests_of_gadgets candGadget_holds
    (passGadget_of_line (lineGadgets_of_core hcore hb))

end RelativizedClasses
