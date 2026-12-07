import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.DispatchLayout

/-! # The size of one complete Sturm coefficient prefix -/

namespace RelativizedClasses

/-- The selected site always returns one compact padded polynomial prefix. -/
theorem sturmSiteDispatchSchedule_resultCount (S : LayerSchedule) (q count ec width : ℕ)
    (site : SturmSiteFields) (rows : Fin 7 → SturmRowPrefixLayout) (kind : ℕ) :
    (sturmSiteDispatchSchedule S q count ec width site rows kind).resultCount = 2 ^ q * 2 ^ q := by
  change (sturmSiteDispatchWorker S q count ec width site rows kind).resultCount = _
  unfold sturmSiteDispatchWorker
  split <;> first
  | rfl
  | (dsimp only [sturmSiteLocalSchedule, LayerSchedule.withInputCount]; split <;> rfl)

end RelativizedClasses
