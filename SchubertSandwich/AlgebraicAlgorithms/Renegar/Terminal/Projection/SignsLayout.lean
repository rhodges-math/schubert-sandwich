import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.IntegerSign
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.CompactSignRows
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.LayerClockResource

/-! # Sign flags for constant projection columns -/

namespace RelativizedClasses

open Complexity

/-- Load only coefficient zero of each projected polynomial. -/
def qeFreeProjectionSignLoad (q offset wire : ℕ) : AddressedGate :=
  let width := (signedWordSignSchedule q).width
  let bit := wire % width
  if bit < 2 ^ q then .copy (offset + (wire / width * (2 ^ q * 2 ^ q) + bit))
  else .constant false

/-- Place one presence bit, then each test's positive and zero flags, then retained bits. -/
def qeFreeProjectionSignGather (q tests wire : ℕ) : AddressedGate :=
  let width := (signedWordSignSchedule q).width
  if wire = 0 then .constant true
  else if wire < 1 + 2 * tests then
    let slot := (wire - 1) / 2 * width
    if (wire - 1) % 2 = 0 then .copy (slot + 1) else .neg slot
  else .copy (tests * width + (wire - (1 + 2 * tests)))

/-- Classify all constant projection columns in parallel, keeping a separate source slice. -/
abbrev qeFreeProjectionSignBank (source : LayerSchedule) (q tests offset sideBase extra : ℕ) :
    LayerSchedule :=
  let workers := (signedWordSignSchedule q).replicate tests
  let bank := source.routeInto (workers.carryAlong extra)
    (workers.carryRoute (qeFreeProjectionSignLoad q offset) (fun i => .copy (sideBase + i)))
  bank.routeInto (bitSource (1 + 2 * tests + extra)) (qeFreeProjectionSignGather q tests)

/-- The sign bank adds the word exponent plus six layers to the source clock. -/
theorem qeFreeProjectionSignBank_depth (source : LayerSchedule) (q tests offset sideBase
    extra : ℕ) :
    (qeFreeProjectionSignBank source q tests offset sideBase extra).depth = source.depth +
      (q + 6) := by
  change source.depth + (1 + ((0 + (1 + q)) + (1 + 2))) + (1 + 0) = _
  omega

/-- Address the sign conversion gates and source suffix copies from the compact layout. -/
theorem qeFreeProjectionSignBank_directory {source : List Bool → LayerSchedule}
    (hS : LayerDirectory source) {q tests offset sideBase extra : List Bool → ℕ}
    (hq : UnaryFn q) (hTests : DirectoryNat tests) (hOffset : DirectoryNat offset)
    (hSide : DirectoryNat sideBase) (hExtra : DirectoryNat extra) :
    LayerDirectory (fun x => qeFreeProjectionSignBank (source x) (q x) (tests x)
      (offset x) (sideBase x) (extra x)) := by
  let c := DirectoryNat.constant
  let N := DirectoryNat.twoPow hq
  let worker := signedWordSignDirectory hq
  have bank : LayerDirectory (fun x =>
      (source x).routeInto (((signedWordSignSchedule (q x)).replicate (tests x)).carryAlong
        (extra x))
        (((signedWordSignSchedule (q x)).replicate (tests x)).carryRoute
          (qeFreeProjectionSignLoad (q x) (offset x)) (fun i => .copy (sideBase x + i)))) := by
    apply hS.routeCarryAlong (worker.replicate hTests) hExtra
    · intro shape layer wire hs _ hw
      let w := worker.width.comp hs
      let n := N.comp hs
      let bit := hw.mod w
      let addr := (hOffset.comp hs).add (((hw.div w).mul (n.mul n)).add bit)
      exact .branch (bit.lt n) (.copy addr) (.constant false)
    · intro shape layer wire hs _ hw
      exact .copy ((hSide.comp hs).add hw)
  let row := (c 1).add ((c 2).mul hTests)
  apply bank.routeInto (LayerDirectory.source (row.add hExtra))
  intro shape layer wire hs _ hw
  let w := worker.width.comp hs
  let r := row.comp hs
  let index := hw.sub (c 1)
  let slot := (index.div (c 2)).mul w
  exact .branch (hw.eq (c 0)) (.constant true)
    (.branch (hw.lt r)
      (.branch ((index.mod (c 2)).eq (c 0)) (.copy (slot.add (c 1))) (.neg slot))
      (.copy (((hTests.comp hs).mul w).add (hw.sub r))))

end RelativizedClasses
