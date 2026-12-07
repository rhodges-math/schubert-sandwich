import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Joint.DegreeGuardWorker
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.SharedInputBank

/-! # Contiguous one-hot guard flags followed by the unchanged normalized frame -/

namespace RelativizedClasses

open Complexity

/-- There is one flag for each code of four radix digits. -/
abbrev neffJointDegreeGuardCount (e : ℕ) : ℕ := 2 ^ (4 * e)

/-- The flag prefix length is computed on its address exponent. -/
theorem neffJointDegreeGuardCount_directory {e : List Bool → ℕ} (he : UnaryFn e) :
    DirectoryNat (fun x => neffJointDegreeGuardCount (e x)) :=
  .twoPow ((UnaryFn.const 4).mul he)

/-- Run every four-degree guard on one shared snapshot and gather their first bits. -/
def neffJointDegreeGuardCore (size q cap e : ℕ) (ports : NeffJointProjectionPorts)
    : LayerSchedule :=
  let worker := fun slot => neffJointDegreeGuardWorker size q cap ports (neffJointDegreeDigits
    e slot)
  let count := neffJointDegreeGuardCount e
  (sturmSharedInputBank (bitSource size) count worker).routeInto (bitSource count)
    (fun i => .copy (i * (worker 0).width))

/-- Place the original source immediately after the first `count` flag bits. -/
def neffJointDegreeGuardGather (coreWidth count wire : ℕ) : AddressedGate :=
  if wire < count then .copy wire else .copy (coreWidth + (wire - count))

/-- Preserve the source through the guard bank and pack its two output blocks. -/
def neffJointDegreeGuardPack (source core : LayerSchedule) (count : ℕ) : LayerSchedule :=
  let T := source.routeInto (core.carryAlong source.width) (core.carryRoute .copy .copy)
  T.routeInto (bitSource (count + source.width)) (neffJointDegreeGuardGather core.width count)

/-- Compute the degree flags once and keep the input needed by the selected projection arm. -/
def neffJointDegreeGuardBank (source : LayerSchedule) (q cap e : ℕ) (ports
    : NeffJointProjectionPorts) :
    LayerSchedule :=
  neffJointDegreeGuardPack source (neffJointDegreeGuardCore source.width q cap e ports)
    (neffJointDegreeGuardCount e)

/-- Relocate a coordinate's fields when the whole normalized frame moves. -/
def NeffProjectionPorts.shift (ports : NeffProjectionPorts) (base : ℕ) : NeffProjectionPorts :=
  ⟨base + ports.numerator, ports.stride, base + ports.denominator, base + ports.degree,
    base + ports.normalized⟩

/-- Both coordinate frames move together after the flag prefix. -/
def NeffJointProjectionPorts.shift (ports : NeffJointProjectionPorts) (base : ℕ) :
    NeffJointProjectionPorts := ⟨ports.real.shift base, ports.imag.shift base⟩

private theorem shiftedPortDirectory {ports : List Bool → NeffProjectionPorts} {base : List
    Bool → ℕ}
    (hp : NeffProjectionPortDirectory ports) (hb : DirectoryNat base) :
    NeffProjectionPortDirectory (fun x => (ports x).shift (base x)) :=
  ⟨hb.add hp.numerator, hp.stride, hb.add hp.denominator, hb.add hp.degree, hb.add hp.normalized⟩

/-- The shifted locations reuse the same coefficient stride. -/
theorem NeffJointProjectionPortDirectory.shift {ports : List Bool → NeffJointProjectionPorts}
    {base : List Bool → ℕ} (hp : NeffJointProjectionPortDirectory ports) (hb : DirectoryNat base) :
    NeffJointProjectionPortDirectory (fun x => (ports x).shift (base x)) :=
  ⟨shiftedPortDirectory hp.real hb, shiftedPortDirectory hp.imag hb⟩

private theorem portDirectory_comp {ports : List Bool → NeffProjectionPorts}
    (h : NeffProjectionPortDirectory ports) {shape : List Bool → List Bool} (hs : shape ∈ FP) :
    NeffProjectionPortDirectory (ports ∘ shape) :=
  ⟨h.numerator.comp hs, h.stride.comp hs, h.denominator.comp hs, h.degree.comp hs,
    h.normalized.comp hs⟩

/-- Describe each of the four-degree equality guards by decoding its four radix digits. -/
theorem neffJointDegreeGuardCore_directory {size q cap e : List Bool → ℕ} (hs : DirectoryNat size)
    (hq : UnaryFn q) (hc : DirectoryNat cap) (he : UnaryFn e)
    {ports : List Bool → NeffJointProjectionPorts} (hp : NeffJointProjectionPortDirectory ports) :
    LayerDirectory (fun x => neffJointDegreeGuardCore (size x) (q x) (cap x) (e x) (ports x)) := by
  let worker x slot :=
    neffJointDegreeGuardWorker (size x) (q x) (cap x) (ports x) (neffJointDegreeDigits (e x) slot)
  let count := neffJointDegreeGuardCount_directory he
  have hWorker {shape : List Bool → List Bool} {slot : List Bool → ℕ}
      (hShape : shape ∈ FP) (hSlot : DirectoryNat slot) :
      LayerDirectory (fun x => worker (shape x) (slot x)) := by
    have hPorts : NeffJointProjectionPortDirectory (ports ∘ shape) :=
      ⟨portDirectory_comp hp.real hShape, portDirectory_comp hp.imag hShape⟩
    exact neffJointDegreeGuardWorker_directory (hs.comp hShape) (hq.comp hShape) (hc.comp hShape)
      hPorts (neffJointDegreeDigits_directory (he.comp hShape) hSlot)
  let h0 := hWorker id_mem_FP (.constant 0)
  have hBank := sturmSharedInputBankDirectory (worker := worker) (LayerDirectory.source hs)
    count h0 hWorker
  unfold neffJointDegreeGuardCore
  apply hBank.routeInto (LayerDirectory.source count)
  intro shape layer wire hShape hLayer hWire
  exact .copy (hWire.mul (h0.width.comp hShape))

/-- All flags and retained offsets come from the compact directory. -/
theorem neffJointDegreeGuardBank_directory {source : List Bool → LayerSchedule}
    (hs : LayerDirectory source) {q cap e : List Bool → ℕ} (hq : UnaryFn q) (hc : DirectoryNat cap)
    (he : UnaryFn e) {ports : List Bool → NeffJointProjectionPorts}
    (hp : NeffJointProjectionPortDirectory ports) :
    LayerDirectory (fun x => neffJointDegreeGuardBank (source x) (q x) (cap x) (e x)
      (ports x)) := by
  let count := neffJointDegreeGuardCount_directory he
  let core := neffJointDegreeGuardCore_directory hs.width hq hc he hp
  let load := hs.routeCarryAlong core hs.width (core := fun _ => .copy) (hold := fun _ => .copy)
    (fun _ _ hi => .copy hi) (fun _ _ hi => .copy hi)
  unfold neffJointDegreeGuardBank neffJointDegreeGuardPack
  apply load.routeInto (LayerDirectory.source (count.add hs.width))
  intro shape layer wire hShape hLayer hWire
  let n := count.comp hShape
  exact .branch (hWire.lt n) (.copy hWire) (.copy ((core.width.comp hShape).add (hWire.sub n)))

end RelativizedClasses
