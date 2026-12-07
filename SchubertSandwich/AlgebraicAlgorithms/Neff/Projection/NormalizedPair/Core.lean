import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Joint.DegreeGuard

/-! # Load the two coordinate normalizations and preserve the Gaussian seed -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Each normalization receives one coefficient-major raw projection row. -/
def neffNormalizedPairLoad (worker : LayerSchedule) (rowWidth wire : ℕ) : AddressedGate :=
  let index := wire % worker.width
  if index < worker.literalCount then .copy (wire / worker.width * rowWidth + index)
  else .constant false

/-- Use independent normalizations and retain exactly the original Gaussian seed. -/
def neffNormalizedPairBank (source worker : LayerSchedule) (q seedBase : ℕ) : LayerSchedule :=
  let pair := worker.replicate 2
  source.routeInto (pair.carryAlong (scaledPolynomialRecordWidth q))
    (pair.carryRoute (neffNormalizedPairLoad worker (2 ^ q * 2 ^ q))
      (fun i => .copy (seedBase + i)))

/-- A normalized row contains the numerator prefix, denominator, and the two degree words. -/
def neffNormalizedCoordinatePorts (q : ℕ) : NeffProjectionPorts :=
  let n := 2 ^ q
  let w := n * n
  ⟨0, n, w, w + n, w + 2 * n⟩

/-- Both coordinate rows share the same local layout. -/
def neffNormalizedPairPorts (q : ℕ) (worker : LayerSchedule) : NeffJointProjectionPorts :=
  let ports := neffNormalizedCoordinatePorts q
  ⟨ports, ports.shift worker.width⟩

/-- The retained seed starts immediately after the two circuit register banks. -/
abbrev neffNormalizedPairSeedBase (worker : LayerSchedule) : ℕ := 2 * worker.width

/-- Both raw rows and the preserved seed are loaded by compact arithmetic on their addresses. -/
theorem neffNormalizedPairBank_directory {source worker : List Bool → LayerSchedule}
    (hs : LayerDirectory source) (hw : LayerDirectory worker) {q seedBase : List Bool → ℕ}
    (hq : UnaryFn q) (hb : DirectoryNat seedBase) :
    LayerDirectory (fun x => neffNormalizedPairBank (source x) (worker x) (q x) (seedBase x)) := by
  let n := DirectoryNat.twoPow hq
  let row := n.mul n
  let seed := ((DirectoryNat.constant 2).mul row).add n
  unfold neffNormalizedPairBank
  apply hs.routeCarryAlong (hw.replicate (.constant 2)) seed
  · intro shape layer wire hShape _ hWire
    let width := hw.width.comp hShape
    let slot := hWire.mod width
    exact .branch (slot.lt (hw.literalCount.comp hShape))
      (.copy (((hWire.div width).mul (row.comp hShape)).add slot)) (.constant false)
  · intro shape layer wire hShape _ hWire
    exact .copy ((hb.comp hShape).add hWire)

/-- The normalized coordinate port fields have a compact directory. -/
theorem neffNormalizedCoordinatePorts_directory {q : List Bool → ℕ} (hq : UnaryFn q) :
    NeffProjectionPortDirectory (fun x => neffNormalizedCoordinatePorts (q x)) := by
  let n := DirectoryNat.twoPow hq
  let w := n.mul n
  exact ⟨.constant 0, n, w, w.add n, w.add ((DirectoryNat.constant 2).mul n)⟩

/-- Both normalized port records use the same word width and compact block offset. -/
theorem neffNormalizedPairPorts_directory {q : List Bool → ℕ} (hq : UnaryFn q)
    {worker : List Bool → LayerSchedule} (hw : LayerDirectory worker) :
    NeffJointProjectionPortDirectory (fun x => neffNormalizedPairPorts (q x) (worker x)) := by
  let h := neffNormalizedCoordinatePorts_directory hq
  exact ⟨h, ⟨hw.width.add h.numerator, h.stride, hw.width.add h.denominator,
    hw.width.add h.degree, hw.width.add h.normalized⟩⟩

/-- The Gaussian seed offset is available from the circuit's directory. -/
theorem neffNormalizedPairSeedBase_directory {worker : List Bool → LayerSchedule}
    (hw : LayerDirectory worker) : DirectoryNat (fun x => neffNormalizedPairSeedBase (worker x)) :=
  (DirectoryNat.constant 2).mul hw.width

/-- The two parallel copies keep their independent dimensions. -/
theorem neffNormalizedPairBank_dimensions (source worker : LayerSchedule) (q seedBase : ℕ) :
    let S := neffNormalizedPairBank source worker q seedBase
    S.literalCount = source.literalCount ∧
      S.resultCount = neffNormalizedPairSeedBase worker + scaledPolynomialRecordWidth q ∧
      S.depth = source.depth + (1 + worker.depth) ∧
      S.width = max source.width (neffNormalizedPairSeedBase worker + scaledPolynomialRecordWidth
        q) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A unary clock for one normalization yields a unary clock for their pair. -/
theorem neffNormalizedPairBank_depth_unary {source worker : List Bool → LayerSchedule}
    (hs : UnaryFn (fun x => (source x).depth)) (hw : UnaryFn (fun x => (worker x).depth))
    (q seedBase : List Bool → ℕ) :
    UnaryFn (fun x => (neffNormalizedPairBank (source x) (worker x) (q x) (seedBase x)).depth) :=
  hs.add ((UnaryFn.const 1).add hw)

end RelativizedClasses
