import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.LayerDirectory
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelScheduleFamily
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Balanced.Disjunction

/-! # Directories for separately routed arithmetic banks -/

namespace RelativizedClasses

open Complexity

/-- A routed operation keeps its side words by taking the second routing
request after the active frame's original width. -/
theorem LayerDirectory.routeCarryAlong {s t : List Bool → LayerSchedule}
    (hs : LayerDirectory s) (ht : LayerDirectory t)
    {extra : List Bool → ℕ} (he : DirectoryNat extra)
    {core hold : List Bool → ℕ → AddressedGate}
    (hc : DirectoryRouter (fun shape _ wire => core shape wire))
    (hh : DirectoryRouter (fun shape _ wire => hold shape wire)) :
    LayerDirectory (fun shape => (s shape).routeInto ((t shape).carryAlong (extra shape))
      ((t shape).carryRoute (core shape) (hold shape))) := by
  apply hs.routeInto (ht.carryAlong he)
  intro shape layer wire hf hl hw
  let width := ht.width.comp hf
  let literal := ht.literalCount.comp hf
  exact .branch (hw.lt width)
    (.branch (hw.lt literal) (hc hf hl hw) (DirectoryGate.constant false))
    (hh hf hl (hw.sub width))

/-- Each separately shaped block uses the same register width and an independent
compact descriptor for its own local gate. -/
theorem parallelScheduleFamilyDirectory {family : List Bool → ℕ → LayerSchedule}
    {blocks width depth : List Bool → ℕ} (hb : DirectoryNat blocks)
    (hw : DirectoryNat width) (hd : DirectoryNat depth)
    (router : ∀ {shape : List Bool → List Bool} {block layer wire : List Bool → ℕ},
      shape ∈ FP → DirectoryNat block → DirectoryNat layer → DirectoryNat wire →
      DirectoryGate (fun x => (family (shape x) (block x)).gate (layer x) (wire x))) :
    LayerDirectory (fun shape => parallelScheduleFamily (family shape)
      (blocks shape) (width shape) (depth shape)) := by
  let W := hb.mul hw
  refine ⟨W, W, hd, W, ?_⟩
  intro shape layer wire hs hl hi
  let w := hw.comp hs
  let b := hi.div w
  exact (router hs b hl (hi.mod w)).inBlock w (b.mul w)

/-- A balanced disjunction just addresses the two previous child bits. -/
theorem balancedDisjunctionDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun shape => balancedDisjunction (q shape)) := by
  let n := DirectoryNat.twoPow hq
  refine ⟨n, DirectoryNat.constant 1, DirectoryNat.ofUnary hq, n, ?_⟩
  intro shape layer wire hs _ hw
  let w := n.comp hs
  let left := (DirectoryNat.constant 2).mul hw
  exact .disj (left.mod w) ((left.add (DirectoryNat.constant 1)).mod w)

end RelativizedClasses
