import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Fraction.SumSchedule
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.ProductDirectory
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks

/-! # Compact addresses for exact denominator-clearing sums -/

namespace RelativizedClasses

open Complexity

private theorem fractionRowDirectory {q t : List Bool → ℕ} (hq : UnaryFn q) (ht : UnaryFn t) :
    LayerDirectory (fun x => fractionRowSchedule (q x) (t x)) := by
  let n := DirectoryNat.twoPow hq
  let K := DirectoryNat.twoPow ht
  let B := wordProductBankDirectory hq ht
  apply (LayerDirectory.source (K.mul ((DirectoryNat.constant 2).mul n))).routeInto
    (B.replicate (K.add (DirectoryNat.constant 1)))
  intro shape layer wire hs _ hw
  let w := n.comp hs
  let width := B.width.comp hs
  let P := (productDirectory hq).width.comp hs
  let row := hw.div width
  let entry := hw.mod width
  let j := entry.div P
  let bit := entry.mod P
  let off := DirectoryNat.branch (row.eq j) bit (w.add bit)
  exact .branch (bit.lt w) (.copy ((j.mul ((DirectoryNat.constant 2).mul w)).add off))
    (DirectoryGate.constant false)

private theorem fractionSumStageDirectory {q t : List Bool → ℕ} (hq : UnaryFn q) (ht : UnaryFn t) :
    LayerDirectory (fun x => fractionSumStage (q x) (t x)) := by
  let n := DirectoryNat.twoPow hq
  let K := DirectoryNat.twoPow ht
  let B := wordProductBankDirectory hq ht
  let sum := wordSumDirectory hq
  apply (fractionRowDirectory hq ht).routeCarryAlong sum n
  · intro shape layer wire hs _ hw
    let w := n.comp hs
    let width := (carryAdderDirectory hq).width.comp hs
    let s := hw.div width
    let b := hw.mod width
    exact .branch ((s.lt (K.comp hs)).and (b.lt w)) (.copy ((s.mul (B.width.comp hs)).add b))
      (DirectoryGate.constant false)
  · intro shape layer wire hs _ hw
    exact .copy (((K.mul B.width).comp hs).add hw)

/-- Determining any connection in the exact fraction sum only uses compact row arithmetic. -/
theorem fractionSumDirectory {q t : List Bool → ℕ} (hq : UnaryFn q) (ht : UnaryFn t) :
    LayerDirectory (fun x => fractionSumSchedule (q x) (t x)) := by
  let n := DirectoryNat.twoPow hq
  apply (fractionSumStageDirectory hq ht).routeInto (LayerDirectory.source ((DirectoryNat.constant
    2).mul n))
  intro shape layer wire hs _ hw
  let w := n.comp hs
  exact .branch (hw.lt w) (.copy hw) (.copy (((wordSumDirectory hq).width.comp hs).add (hw.sub w)))

end RelativizedClasses
