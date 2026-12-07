import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Network.Core
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.OutputRead
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Leaf.ScheduleLayout

/-! # The chart output consists of one count, clipped rows and the retained input -/

namespace RelativizedClasses

open PolynomialSystems

/-- Initialize the one-test leaves, then merge adjacent packets using the shared query words. -/
noncomputable def recoveryChartRootRegisters (S : LayerSchedule)
    (q t c m D levels slots wordStart : ℕ) : LayerSchedule :=
  let leaves := recoveryLeafSchedule S q D levels slots m wordStart
  let network := recoverySignNetwork q slots S.width t c m D wordStart levels levels
  leaves.routeInto network AddressedGate.copy

end RelativizedClasses
