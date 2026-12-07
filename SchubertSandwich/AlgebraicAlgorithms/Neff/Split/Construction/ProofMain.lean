import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction.ProofConditional
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction2.TestSelMain
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSturm.Main
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Factor.Main

/-! # Uniform real splitting and linear-leaf readout

Compose the uniform contour tests and the factor computation through the
padded binary tree. The output gives the exact rational record at each leaf.
-/

namespace RelativizedClasses

/-- The addressed real-root splitting stage of Neff's algorithm. -/
theorem neffRealSplitSchedule : NeffRealSplitSchedule :=
  neffRealSplitSchedule_of_tests_factors (neffSelectionTests_of_sturmCore neffSturmCore)
    neffFactorStep

end RelativizedClasses
