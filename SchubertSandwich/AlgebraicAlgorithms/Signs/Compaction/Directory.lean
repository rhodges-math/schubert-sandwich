import SchubertSandwich.AlgebraicAlgorithms.Signs.Compaction.Stable.Circuit
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.BitTests
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.ProductDirectory

/-! # Compact rank and stable compaction directories -/

namespace RelativizedClasses

open Complexity

private theorem prefixCountDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => prefixCountSchedule (q x)) := by
  let n := DirectoryNat.twoPow hq
  let S := wordSumDirectory hq
  let A := carryAdderDirectory hq
  apply (LayerDirectory.source n).routeInto (S.replicate n)
  intro shape layer wire hs _ hw
  let w := S.width.comp hs
  let a := A.width.comp hs
  let term := (hw.mod w).div a
  exact .branch ((term.lt (hw.div w)).and ((hw.mod w |>.mod a).eq (DirectoryNat.constant 0)))
    (.copy term) (DirectoryGate.constant false)

private theorem retainedPrefixCountsDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => retainedPrefixCounts (q x)) := by
  let n := DirectoryNat.twoPow hq
  exact (LayerDirectory.source n).routeCarryAlong (prefixCountDirectory hq) n
    (fun _ _ hw => .copy hw) (fun _ _ hw => .copy hw)

private theorem mismatchStageDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => mismatchStage (q x)) := by
  let n := DirectoryNat.twoPow hq
  let hq' := hq.add (UnaryFn.const 1)
  let B := balancedDisjunctionDirectory hq'
  apply (retainedPrefixCountsDirectory hq).routeInto (B.replicate (n.mul n))
  intro shape layer wire hs _ hw
  let width := n.comp hs
  let big := B.width.comp hs
  let slot := hw.div big
  let rank := slot.div width
  let source := slot.mod width
  let bit := hw.mod big
  let place := (source.mul ((wordSumDirectory hq).width.comp hs)).add bit
  exact .branch (bit.lt width) (.branch (rank.testBit bit) (.neg place) (.copy place))
    (.branch (bit.eq width) (.neg (((prefixCountDirectory hq).width.comp hs).add source))
      (DirectoryGate.constant false))

/-- Match passing sources with their compact ranks on short addresses. -/
theorem rankMatchingDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => rankMatchingSchedule (q x)) := by
  let n := DirectoryNat.twoPow hq
  let width := DirectoryNat.twoPow (hq.add (UnaryFn.const 1))
  apply (mismatchStageDirectory hq).routeInto (LayerDirectory.source (n.mul n))
  intro shape layer wire hs _ hw
  exact .neg (hw.mul (width.comp hs))

/-- Each gather computes its source address and selected bit using compact arithmetic. -/
theorem stableCompactDirectory {source : List Bool → LayerSchedule} (hs : LayerDirectory source)
    {q width : List Bool → ℕ} (hq : UnaryFn q) (hw : DirectoryNat width)
    {flags payload : List Bool → ℕ → AddressedGate}
    (hf : DirectoryRouter (fun shape _ wire => flags shape wire))
    (hp : DirectoryRouter (fun shape _ wire => payload shape wire)) :
    LayerDirectory (fun x => stableCompactSchedule (source x) (q x) (width x) (flags x)
      (payload x)) := by
  let N := DirectoryNat.twoPow hq
  let rows := N.mul hw
  let R := rankMatchingDirectory hq
  have hRanks := hs.routeCarryAlong R rows hf hp
  have hTerms : DirectoryRouter (fun shape _ wire => compactTermGate (q shape) (width shape)
    wire) := by
    intro shape layer wire hx _ hi
    let n := N.comp hx
    let w := hw.comp hx
    let slot := hi.div n
    let rank := slot.div w
    let bit := slot.mod w
    let source := hi.mod n
    exact .conj ((rank.mul n).add source)
      ((R.width.comp hx).add ((source.mul w).add bit))
  apply (hRanks.routeInto ((balancedDisjunctionDirectory hq).replicate rows) hTerms).routeInto
    (LayerDirectory.source rows)
  intro shape layer wire hx _ hi
  exact .copy (hi.mul (N.comp hx))

end RelativizedClasses
