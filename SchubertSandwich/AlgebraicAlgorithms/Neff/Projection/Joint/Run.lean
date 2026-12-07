import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Dispatch.Bounded
import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Joint.ShapeBounds
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelPairSchedule

/-! # Run the two coordinate projections with one joint precision -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- The two prepared projection pairs occupy distinct register addresses. -/
structure NeffJointProjectionPorts where
  /-- The register addresses for the real-coordinate projection. -/
  real : NeffProjectionPorts
  /-- The register addresses for the imaginary-coordinate projection. -/
  imag : NeffProjectionPorts

/-- Select the registers for one coordinate. -/
def NeffJointProjectionPorts.select (ports : NeffJointProjectionPorts) : RootCoordinate →
    NeffProjectionPorts
  | .real => ports.real
  | .imag => ports.imag

/-- A joint arm uses the same projected coefficient width and guard precision for both circuits. -/
abbrev neffJointProjectionWorker (size : ℕ) (wordExponent : List Bool → ℕ)
    (family : List Bool → LayerSchedule) (constant power q cap layer bits precision : ℕ)
    (d : NeffJointProjectionDegrees) (ports : NeffProjectionPorts) : LayerSchedule :=
  neffProjectionBoundedDispatch (bitSource size) wordExponent family constant power q cap
    (neffCoordinateWidth layer bits) (neffJointProjectionGuard layer bits precision d)
      size.size ports

/-- The two fixed-size coordinate outputs precede the unmodified source frame. -/
abbrev neffJointProjectionRunCore (size : ℕ) (wordExponent : List Bool → ℕ)
    (family : List Bool → LayerSchedule) (constant power q cap layer bits precision : ℕ)
    (d : NeffJointProjectionDegrees) (ports : NeffJointProjectionPorts) : LayerSchedule :=
  let worker := neffJointProjectionWorker size wordExponent family constant power q cap layer
    bits precision d
  ((worker ports.real).parallelPair (worker ports.imag)).parallelPair (bitSource size)

/-- The normalized coordinate registers and source polynomial are read in one common frame. -/
abbrev neffJointProjectionRun (source : LayerSchedule) (wordExponent : List Bool → ℕ)
    (family : List Bool → LayerSchedule) (constant power q cap layer bits precision : ℕ)
    (d : NeffJointProjectionDegrees) (ports : NeffJointProjectionPorts) : LayerSchedule :=
  source.routeInto (neffJointProjectionRunCore source.width wordExponent family constant power q cap
    layer bits precision d ports) AddressedGate.copy

/-- The real and imaginary prefixes have the same width. -/
def neffJointProjectionBase (q cap : ℕ) : RootCoordinate → ℕ
  | .real => 0
  | .imag => neffProjectionDispatchOutputWidth q cap

/-- The original frame begins just after both padded coordinate outputs. -/
abbrev neffJointProjectionRetainedBase (q cap : ℕ) : ℕ := 2 * neffProjectionDispatchOutputWidth
    q cap

/-- Both sets of register addresses are computed from the compact shape. -/
structure NeffJointProjectionPortDirectory (ports : List Bool → NeffJointProjectionPorts)
    : Prop where
  real : NeffProjectionPortDirectory (fun x => (ports x).real)
  imag : NeffProjectionPortDirectory (fun x => (ports x).imag)

/-- Both coordinate circuits have compact directories and run on the same source literals. -/
theorem neffJointProjectionRun_directory {source : List Bool → LayerSchedule}
    (hSource : LayerDirectory source) {wordExponent : List Bool → ℕ} (hExponent : UnaryFn
      wordExponent)
    {family : List Bool → LayerSchedule} (hFamily : LayerDirectory family) (constant power : ℕ)
    {q cap layer bits precision : List Bool → ℕ} (hq : UnaryFn q) (hc : DirectoryNat cap)
    (hl : DirectoryNat layer) (hb : DirectoryNat bits) (hp : DirectoryNat precision)
    {d : List Bool → NeffJointProjectionDegrees} (hd : NeffJointProjectionDegreeDirectory d)
    {ports : List Bool → NeffJointProjectionPorts} (hPorts : NeffJointProjectionPortDirectory
      ports) :
    LayerDirectory (fun x => neffJointProjectionRun (source x) wordExponent family constant power
      (q x) (cap x) (layer x) (bits x) (precision x) (d x) (ports x)) := by
  let hs := LayerDirectory.source hSource.width
  let hw := neffCoordinateWidth_directory hl hb
  let hg := neffJointProjectionGuard_directory hl hb hp hd
  have hR := neffProjectionBoundedDispatch_directory hs hExponent hFamily constant power hq hc hw hg
    hSource.width.size_unary hPorts.real
  have hI := neffProjectionBoundedDispatch_directory hs hExponent hFamily constant power hq hc hw hg
    hSource.width.size_unary hPorts.imag
  apply hSource.routeInto ((hR.parallelPair hI).parallelPair hs)
  intro shape layer wire hShape hLayer hWire
  exact .copy hWire

end RelativizedClasses
