import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.ReadBranch.Core
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.SpecializedReadGuardedWord

/-! # The final endpoint schedule of one specialized branch -/

namespace RelativizedClasses.SturmProjectionBranch

/-- A branch reads a previous projection row and returns one guarded endpoint word. -/
def schedule (B : SturmProjectionBranch) (S : LayerSchedule) : LayerSchedule :=
  sturmGuardedEndpointWord (B.endpointFrame S) B.q (B.endpointRegisters S)
    (B.endpointGuard S false) (B.endpointGuard S true)

end RelativizedClasses.SturmProjectionBranch
