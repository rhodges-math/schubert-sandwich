import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Dispatch.Guard
import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.SplitRun

/-! # Mask and truncate one projection arm to the common output frame -/

namespace RelativizedClasses

open Complexity

/-- The original source holds prepared coefficient words and two runtime degree words. -/
structure NeffProjectionPorts where
  /-- The base address of the numerator coefficient words. -/
  numerator : ℕ
  /-- The distance between consecutive numerator coefficient addresses. -/
  stride : ℕ
  /-- The base address of the common denominator word. -/
  denominator : ℕ
  /-- The base address of the raw degree word. -/
  degree : ℕ
  /-- The base address of the normalized degree word. -/
  normalized : ℕ

/-- Each register address is computed on the compact parameter word. -/
structure NeffProjectionPortDirectory (ports : List Bool → NeffProjectionPorts) : Prop where
  numerator : DirectoryNat (fun x => (ports x).numerator)
  stride : DirectoryNat (fun x => (ports x).stride)
  denominator : DirectoryNat (fun x => (ports x).denominator)
  degree : DirectoryNat (fun x => (ports x).degree)
  normalized : DirectoryNat (fun x => (ports x).normalized)

/-- The count word is followed by exactly the degree cap's number of fraction slots. -/
abbrev neffProjectionDispatchOutputWidth (q cap : ℕ) := 2 ^ q + cap * neffRealSplitRecordWidth q

/-- The degree words are saved in ordinary raw-then-normalized order. -/
def neffProjectionDegreeRoute (q : ℕ) (ports : NeffProjectionPorts) (wire : ℕ) : AddressedGate :=
  if wire < 2 ^ q then .copy (ports.degree + wire)
  else .copy (ports.normalized + (wire - 2 ^ q))

/-- The in-cap prefix ignores old workspace and uses zeros beyond the arm's output. -/
def neffProjectionTruncateRoute (arm : LayerSchedule) (wire : ℕ) : AddressedGate :=
  if wire < arm.resultCount then .copy wire else .constant false

/-- The degree words survive the arm's computation in a separate register suffix. -/
abbrev neffProjectionCarryDegrees (arm : LayerSchedule) (sourceWidth q : ℕ)
    (ports : NeffProjectionPorts) : LayerSchedule :=
  (bitSource sourceWidth).routeInto (arm.carryAlong (2 * 2 ^ q))
    (arm.carryRoute AddressedGate.copy (neffProjectionDegreeRoute q ports))

/-- Read the degree guard while saving the shortened and padded record prefix. -/
abbrev neffProjectionApplyDegreeGuard (arm : LayerSchedule)
    (sourceWidth q cap degree normalized : ℕ) (ports : NeffProjectionPorts) : LayerSchedule :=
  let G := neffProjectionDegreeGuard q cap degree normalized
  (neffProjectionCarryDegrees arm sourceWidth q ports).routeInto
    (G.carryAlong (neffProjectionDispatchOutputWidth q cap))
    (G.carryRoute (fun i => .copy (arm.width + i)) (neffProjectionTruncateRoute arm))

/-- A mismatching degree pair contributes a zero frame to the outer disjunction. -/
abbrev neffProjectionGuardedArm (arm : LayerSchedule) (sourceWidth q cap degree normalized : ℕ)
    (ports : NeffProjectionPorts) : LayerSchedule :=
  let G := neffProjectionDegreeGuard q cap degree normalized
  (neffProjectionApplyDegreeGuard arm sourceWidth q cap degree normalized ports).routeInto
    (bitSource (neffProjectionDispatchOutputWidth q cap)) (fun i => .conj 0 (G.width + i))

/-- All guard and truncation addresses are computed on compact parameters. -/
theorem neffProjectionGuardedArm_directory {arm : List Bool → LayerSchedule}
    (hArm : LayerDirectory arm) {sourceWidth q cap degree normalized : List Bool → ℕ}
    (hSource : DirectoryNat sourceWidth) (hQ : UnaryFn q) (hCap : DirectoryNat cap)
    (hDegree : DirectoryNat degree) (hNormalized : DirectoryNat normalized)
    {ports : List Bool → NeffProjectionPorts} (hPorts : NeffProjectionPortDirectory ports) :
    LayerDirectory (fun x => neffProjectionGuardedArm (arm x) (sourceWidth x) (q x) (cap x)
      (degree x) (normalized x) (ports x)) := by
  let N := DirectoryNat.twoPow hQ
  let fields := (DirectoryNat.constant 2).mul N
  let record := (DirectoryNat.constant 1).add ((DirectoryNat.constant 3).mul N)
  let output := N.add (hCap.mul record)
  let guard := neffProjectionDegreeGuard_directory hQ hCap hDegree hNormalized
  have hRoute : DirectoryRouter (fun x _ wire => neffProjectionDegreeRoute (q x) (ports x)
    wire) := by
    intro shape _ wire hs _ hw
    let n := N.comp hs
    exact .branch (hw.lt n) (.copy ((hPorts.degree.comp hs).add hw))
      (.copy ((hPorts.normalized.comp hs).add (hw.sub n)))
  have hCarry : LayerDirectory (fun x => neffProjectionCarryDegrees (arm x) (sourceWidth x)
      (q x) (ports x)) :=
    (LayerDirectory.source hSource).routeCarryAlong hArm fields (fun _ _ hw => .copy hw) hRoute
  have hGuarded : LayerDirectory (fun x => neffProjectionApplyDegreeGuard (arm x) (sourceWidth x)
      (q x) (cap x) (degree x) (normalized x) (ports x)) :=
    hCarry.routeCarryAlong guard output (fun hs _ hw => .copy ((hArm.width.comp hs).add hw))
      (fun hs _ hw => .branch (hw.lt (hArm.resultCount.comp hs)) (.copy hw) (.constant false))
  apply hGuarded.routeInto (LayerDirectory.source output)
  intro shape _ wire hs _ hw
  exact .conj (DirectoryNat.constant 0) ((guard.width.comp hs).add hw)

end RelativizedClasses
