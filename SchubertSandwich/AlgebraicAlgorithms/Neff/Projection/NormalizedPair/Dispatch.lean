import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.NormalizedPair.Tags
import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.LayerDispatchRead

/-! # Select the static projection normalization by its recovered raw degree -/

namespace RelativizedClasses

open Complexity

/-- Expose each nonzero polynomial's unique raw-degree flag and retain the polynomial. -/
abbrev neffNormalizedRawMask (q : ℕ) : LayerSchedule :=
  let n := 2 ^ q
  let D := parallelDegreeMask q
  (bitSource (n * n)).routeInto (D.carryAlong (n * n)) (D.carryRoute .copy .copy)

/-- Load the retained raw row before applying its fixed-degree normalization. -/
abbrev neffNormalizedCoordinateLoad (q : ℕ) (worker : LayerSchedule) : LayerSchedule :=
  let F := neffNormalizedRawMask q
  let base := (parallelDegreeMask q).width
  (bitSource F.width).routeInto worker (fun i => .copy (base + i))

/-- Every slot returns the same normalized record layout, including its raw degree. -/
def neffNormalizedCoordinateArm (q rawDegree : ℕ) (worker : LayerSchedule) : LayerSchedule :=
  neffNormalizedCoordinateTags (neffNormalizedCoordinateLoad q worker) q rawDegree

/-- Read the one hot degree and retain just its normalized record. -/
def neffNormalizedCoordinateDispatch (q workspace clock : ℕ) (worker : ℕ → LayerSchedule)
    : LayerSchedule :=
  neffLayerDispatch (neffNormalizedRawMask q) q (neffNormalizedCoordinatePayload q) workspace clock
    (fun i => neffNormalizedCoordinateArm q i (worker i)) AddressedGate.copy

/-- Address the raw degree mask and the copied coefficient prefix from the word exponent. -/
theorem neffNormalizedRawMask_directory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => neffNormalizedRawMask (q x)) := by
  let n := DirectoryNat.twoPow hq
  let w := n.mul n
  exact (LayerDirectory.source w).routeCarryAlong (parallelDegreeMaskDirectory hq) w
    (fun _ _ h => .copy h) (fun _ _ h => .copy h)

/-- Describe the indicated raw-degree normalization arm together with its degree tag and retained
fields. -/
theorem neffNormalizedCoordinateArm_directory {q rawDegree : List Bool → ℕ}
    (hq : UnaryFn q) (hd : DirectoryNat rawDegree) {worker : List Bool → LayerSchedule}
    (hw : LayerDirectory worker) :
    LayerDirectory (fun x => neffNormalizedCoordinateArm (q x) (rawDegree x) (worker x)) := by
  let F := neffNormalizedRawMask_directory hq
  let D := parallelDegreeMaskDirectory hq
  have h := (LayerDirectory.source F.width).routeInto hw (route := fun x i =>
    .copy ((parallelDegreeMask (q x)).width + i)) (fun hs _ h => .copy ((D.width.comp hs).add h))
  exact neffNormalizedCoordinateTags_directory h hq hd

/-- A compact directory for fixed-degree normalization extends through the degree dispatch. -/
theorem neffNormalizeDispatch_directory {q workspace clock : List Bool → ℕ}
    (hq : UnaryFn q) (hw : DirectoryNat workspace) (hc : DirectoryNat clock)
    {worker : List Bool → ℕ → LayerSchedule}
    (hWorker : ∀ {shape : List Bool → List Bool} {d : List Bool → ℕ},
      shape ∈ FP → DirectoryNat d → LayerDirectory (fun x => worker (shape x) (d x))) :
    LayerDirectory (fun x => neffNormalizedCoordinateDispatch (q x) (workspace x) (clock x)
      (worker x)) := by
  let n := DirectoryNat.twoPow hq
  let payload := (n.mul n).add ((DirectoryNat.constant 3).mul n)
  unfold neffNormalizedCoordinateDispatch
  exact neffLayerDispatch_directory (neffNormalizedRawMask_directory hq) hq payload hw hc
    (fun hs hd => neffNormalizedCoordinateArm_directory (hq.comp hs) hd (hWorker hs hd))
    (fun _ h => .copy h)

/-- All static degrees have this same output width. -/
theorem neffNormalizedCoordinateArm_resultCount (q d : ℕ) (worker : LayerSchedule) :
    (neffNormalizedCoordinateArm q d worker).resultCount = neffNormalizedCoordinatePayload q := rfl

end RelativizedClasses
