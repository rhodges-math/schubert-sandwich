import SchubertSandwich.Paper.ConditionalBox.BoxIntervalTheorem
import SchubertSandwich.Paper.TargetPrefix.GapComponents

/-! # Width at the pivot selected by the score gap -/

namespace Sandwich

/-- The component containing the target coordinate satisfies (6.29). -/
theorem targetAdmissibleGapWidth_spec : TargetAdmissibleGapWidth :=
  targetAdmissibleGap_of_components targetAdmissibleBoxComponents_spec

end Sandwich
