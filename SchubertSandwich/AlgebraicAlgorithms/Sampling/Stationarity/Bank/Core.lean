import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.DeformBank.Sampling
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks

/-! # Prepend the constant term of the sampling objective -/

namespace RelativizedClasses

open Complexity

/-- The first row is the moment objective. Every later row is copied one row left. -/
def samplingObjectiveRoute (q n d radix wire : ℕ) : AddressedGate :=
  let N := 2 ^ q
  let W := N * N
  let slot := wire / N
  if wire < W then
    if slot % radix = 0 then
      stationarityMomentRoute (n + 1) radix d (fun _ => 1) 0 (slot / radix) (wire % N)
    else .constant false
  else .copy (wire - W)

/-- The new register prefix contains the objective followed by all deformation rows. -/
abbrev samplingObjectiveBank (source : LayerSchedule) (q n d radix : ℕ) : LayerSchedule :=
  source.routeInto (bitSource ((n + 2) * (2 ^ q * 2 ^ q))) (samplingObjectiveRoute q n d radix)

/-- The directory tests the leading row and the low radix digit. -/
theorem samplingObjectiveRoute_directory {q n d radix : List Bool → ℕ}
    (hq : UnaryFn q) (hn : UnaryFn n) (hd : DirectoryNat d) (hB : DirectoryNat radix) :
    DirectoryRouter (fun shape _ wire => samplingObjectiveRoute (q shape) (n shape)
      (d shape) (radix shape) wire) := by
  intro shape layer wire hp _ hw
  let N := (DirectoryNat.twoPow hq).comp hp
  let W := N.mul N
  let B := hB.comp hp
  let slot := hw.div N
  have hLiteral := stationarityMomentRoute_directory
    (values := fun _ _ => 1) (hn.add (.const 1)) hB hd (UnaryFn.const 0)
    (fun _ _ => .constant 1) (fun _ _ => by decide) hp (.constant 0)
    (slot.div B) (hw.mod N)
  exact .branch (hw.lt W)
    (.branch ((slot.mod B).eq (.constant 0)) hLiteral (.constant false)) (.copy (hw.sub W))

/-- Prepending the objective has a compact directory for every rank and degree. -/
theorem samplingObjectiveBank_directory {source : List Bool → LayerSchedule}
    {q n d radix : List Bool → ℕ} (hs : LayerDirectory source) (hq : UnaryFn q) (hn : UnaryFn n)
    (hd : DirectoryNat d) (hB : DirectoryNat radix) :
    LayerDirectory (fun shape => samplingObjectiveBank (source shape) (q shape) (n shape)
      (d shape) (radix shape)) := by
  let N := DirectoryNat.twoPow hq
  let T := LayerDirectory.source ((DirectoryNat.ofUnary (hn.add (.const 2))).mul (N.mul N))
  exact hs.routeInto T (samplingObjectiveRoute_directory hq hn hd hB)

end RelativizedClasses
