import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Tree.Main
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Node.Main

/-! # The target from the two remaining interfaces -/

namespace RelativizedClasses

/-- The real split schedule from the selection tests and the factor step. -/
theorem neffRealSplitSchedule_of_tests_factors (hT : NeffSelectionTests) (hF : NeffFactorStep) :
    NeffRealSplitSchedule :=
  neffRealSplitSchedule_of_nodeStep (neffNodeStep_of_tests_factors hT hF)

end RelativizedClasses
