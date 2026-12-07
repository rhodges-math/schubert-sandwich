import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks

/-! # Run a circuit on one contiguous bank and retain another bank -/

namespace RelativizedClasses

open Complexity

/-- Copy the circuit's operands and the retained registers from their separate addresses. -/
abbrev stationarityRunRetaining (source worker : LayerSchedule) (coreBase sideBase extra : ℕ) :
    LayerSchedule :=
  source.routeInto (worker.carryAlong extra) (worker.carryRoute
    (fun j => .copy (coreBase + j)) (fun j => .copy (sideBase + j)))

/-- The stationarity frame directory composes the circuit with a retained side segment. -/
theorem stationarityRunRetaining_directory {source worker : List Bool → LayerSchedule}
    (hs : LayerDirectory source) (hw : LayerDirectory worker)
    {coreBase sideBase extra : List Bool → ℕ}
    (hc : DirectoryNat coreBase) (hb : DirectoryNat sideBase) (he : DirectoryNat extra) :
    LayerDirectory (fun x => stationarityRunRetaining (source x) (worker x)
      (coreBase x) (sideBase x) (extra x)) :=
  hs.routeCarryAlong hw he (fun hf _ hi => .copy ((hc.comp hf).add hi))
    (fun hf _ hi => .copy ((hb.comp hf).add hi))

/-- A retained bank leaves each core output equal to its independent computation. -/
theorem stationarityRunRetaining_core (source worker : LayerSchedule)
    (coreBase sideBase extra : ℕ) (input : Fin source.literalCount → Bool)
    (wire : Fin worker.width) :
    let S := stationarityRunRetaining source worker coreBase sideBase extra
    S.contents input S.depth wire.val =
      worker.contents (fun i => source.contents input source.depth (coreBase + i.val))
        worker.depth wire.val := by
  intro S
  let route := worker.carryRoute (fun j => .copy (coreBase + j)) (fun j => .copy (sideBase + j))
  change (source.routeInto (worker.carryAlong extra) route).contents input
    (source.routeInto (worker.carryAlong extra) route).depth wire.val = _
  rw [LayerSchedule.routeCarryAlong_contents, LayerSchedule.carryAlong_core _ _ _ wire.isLt]
  all_goals rfl

/-- The side bank starts just after the circuit's register array. -/
theorem stationarityRunRetaining_saved (source worker : LayerSchedule)
    (coreBase sideBase extra : ℕ) (input : Fin source.literalCount → Bool) (i : Fin extra) :
    let S := stationarityRunRetaining source worker coreBase sideBase extra
    S.contents input S.depth (worker.width + i.val) =
      source.contents input source.depth (sideBase + i.val) := by
  intro S
  let route := worker.carryRoute (fun j => .copy (coreBase + j)) (fun j => .copy (sideBase + j))
  change (source.routeInto (worker.carryAlong extra) route).contents input
    (source.routeInto (worker.carryAlong extra) route).depth (worker.width + i.val) = _
  rw [LayerSchedule.routeCarryAlong_contents, LayerSchedule.carryAlong_retained _ _ _ le_rfl]
  all_goals rfl

end RelativizedClasses
