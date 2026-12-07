import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks

/-! # Finite compositions of routed parallel stages -/

namespace RelativizedClasses

/-- A stage family and the routing layer that loads its literals. -/
structure RoutedLayerStage where
  /-- The parallel computation at this stage. -/
  schedule : List Bool → LayerSchedule
  /-- The gates that read the preceding stage's final registers. -/
  route : List Bool → ℕ → AddressedGate

/-- Run each stage after one literal routing layer. -/
def routedLayerStages (seed : List Bool → LayerSchedule) (stages : List RoutedLayerStage)
    (packet : List Bool) : LayerSchedule :=
  stages.foldl (fun prior stage => prior.routeInto (stage.schedule packet) (stage.route packet))
    (seed packet)

/-- An empty list of routed stages leaves the seed schedule unchanged. -/
@[simp]
private theorem routedLayerStages_nil (seed : List Bool → LayerSchedule) (packet : List Bool) :
    routedLayerStages seed [] packet = seed packet := rfl

/-- A nonempty list starts by routing the seed through its first stage. -/
@[simp] theorem routedLayerStages_cons (seed : List Bool → LayerSchedule)
    (stage : RoutedLayerStage) (stages : List RoutedLayerStage) (packet : List Bool) :
    routedLayerStages seed (stage :: stages) packet =
      routedLayerStages (fun p => (seed p).routeInto (stage.schedule p) (stage.route p))
        stages packet :=
  rfl

/-- The combined computation reads the seed's literal bank. -/
@[simp] private theorem routedLayerStages_literalCount (seed : List Bool → LayerSchedule)
    (stages : List RoutedLayerStage) (packet : List Bool) :
    (routedLayerStages seed stages packet).literalCount = (seed packet).literalCount := by
  induction stages generalizing seed with
  | nil => rfl
  | cons stage stages ih =>
    rw [routedLayerStages_cons, ih]

end RelativizedClasses
