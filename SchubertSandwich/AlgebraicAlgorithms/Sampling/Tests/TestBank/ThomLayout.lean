import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.TestBank.ThomDerivative
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks

/-! # Append an independent bank of parameter derivatives -/

namespace RelativizedClasses

open Complexity

/-- All derivative orders run in independent blocks of the same dimensions. -/
abbrev samplingThomFamily (q count base orders : ℕ) : LayerSchedule :=
  let worker := chartHasseNumeratorSchedule q count base 0
  parallelScheduleFamily (chartHasseNumeratorSchedule q count base) orders worker.width worker.depth

/-- Each derivative block loads the same parameter prefix. -/
def samplingThomLoad (q width parameterStart wire : ℕ) : AddressedGate :=
  let offset := wire % width
  if offset < 2 ^ q * 2 ^ q then .copy (parameterStart + offset) else .constant false

/-- Existing output addresses stay in place, followed by dense derivative prefixes. -/
def samplingThomGather (q width familyWidth retained wire : ℕ) : AddressedGate :=
  if wire < retained then .copy (familyWidth + wire)
  else
    let localWire := wire - retained
    let W := 2 ^ q * 2 ^ q
    .copy (localWire / W * width + localWire % W)

/-- Append orders starting from zero without changing any preserved register address. -/
abbrev samplingThomBank (source : LayerSchedule) (q count base orders retained parameterStart : ℕ) :
    LayerSchedule :=
  let W := 2 ^ q * 2 ^ q
  let worker := chartHasseNumeratorSchedule q count base 0
  let family := samplingThomFamily q count base orders
  let frame := source.routeInto (family.carryAlong retained)
    (family.carryRoute (samplingThomLoad q worker.width parameterStart) AddressedGate.copy)
  frame.routeInto (bitSource (retained + orders * W)) (samplingThomGather q worker.width
    family.width retained)

/-- The derivative block's ordinal is the circuit order in the compact directory. -/
theorem samplingThomFamily_directory {q count base orders : List Bool → ℕ}
    (hq : UnaryFn q) (hc : DirectoryNat count) (hb : DirectoryNat base) (ho : DirectoryNat orders) :
    LayerDirectory (fun x => samplingThomFamily (q x) (count x) (base x) (orders x)) := by
  let worker := chartHasseNumeratorSchedule_directory hq hc hb (.constant 0)
  apply parallelScheduleFamilyDirectory ho worker.width worker.depth
  intro shape block layer wire hp hBlock hl hw
  exact (chartHasseNumeratorSchedule_directory (hq.comp hp) (hc.comp hp) (hb.comp hp) hBlock).router
    id_mem_FP hl hw

/-- Retention and gathering use arithmetic on the prefix and derivative row addresses. -/
theorem samplingThomBank_directory {source : List Bool → LayerSchedule}
    {q count base orders retained parameterStart : List Bool → ℕ}
    (hs : LayerDirectory source) (hq : UnaryFn q) (hc : DirectoryNat count) (hb : DirectoryNat base)
    (ho : DirectoryNat orders) (hp : DirectoryNat retained) (hStart : DirectoryNat parameterStart) :
    LayerDirectory (fun x => samplingThomBank (source x) (q x) (count x) (base x) (orders x)
      (retained x) (parameterStart x)) := by
  let N := DirectoryNat.twoPow hq
  let W := N.mul N
  let worker := chartHasseNumeratorSchedule_directory hq hc hb (.constant 0)
  let family := samplingThomFamily_directory hq hc hb ho
  have hIn : DirectoryRouter (fun x _ wire => samplingThomLoad (q x)
      (chartHasseNumeratorSchedule (q x) (count x) (base x) 0).width (parameterStart x) wire) := by
    intro shape _ wire hshape _ hw
    let slot := hw.mod (worker.width.comp hshape)
    exact .branch (slot.lt (W.comp hshape)) (.copy ((hStart.comp hshape).add slot))
      (.constant false)
  let frame := hs.routeCarryAlong family hp
    (core := fun x => samplingThomLoad (q x)
      (chartHasseNumeratorSchedule (q x) (count x) (base x) 0).width (parameterStart x))
    (hold := fun _ => AddressedGate.copy) hIn (fun _ _ hw => .copy hw)
  apply frame.routeInto (LayerDirectory.source (hp.add (ho.mul W)))
  intro shape _ wire hshape _ hw
  let n := W.comp hshape
  let p := hp.comp hshape
  let i := hw.sub p
  exact .branch (hw.lt p) (.copy ((family.width.comp hshape).add hw))
    (.copy (((i.div n).mul (worker.width.comp hshape)).add (i.mod n)))

end RelativizedClasses
