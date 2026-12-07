import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelDegreeScan
import SchubertSandwich.AlgebraicAlgorithms.Algebra.FirstPassingDirectory
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.BitTests

/-! # Uniform addresses for reading the degree of a coefficient stream -/

namespace RelativizedClasses

open Complexity

private theorem highestPassingMaskDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => highestPassingMask (q x)) := by
  let n := DirectoryNat.twoPow hq
  apply (LayerDirectory.source n).routeInto (firstPassingDirectory hq)
  intro shape layer wire hs _ hw
  exact .copy ((n.comp hs).sub (hw.add (DirectoryNat.constant 1)))

/-- The highest passing address is selected and then encoded using compact bit tests. -/
theorem highestPassingDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => highestPassingSchedule (q x)) := by
  let n := DirectoryNat.twoPow hq
  let hbits := DirectoryNat.ofUnary hq
  have stage : LayerDirectory (fun x => (highestPassingMask (q x)).routeInto
      ((balancedDisjunction (q x)).replicate (q x)) (highestPassingBitRoute (q x))) := by
    apply (highestPassingMaskDirectory hq).routeInto ((balancedDisjunctionDirectory
      hq).replicate hbits)
    intro shape layer wire hs _ hw
    let N := n.comp hs
    let j := hw.mod N
    let address := N.sub (j.add (DirectoryNat.constant 1))
    exact .branch (address.testBit (hw.div N)) (.copy j) (DirectoryGate.constant false)
  apply stage.routeInto (LayerDirectory.source hbits)
  intro shape layer wire hs _ hw
  exact .copy (hw.mul (n.comp hs))

/-- Dense coefficient indexing requires only one extra address multiplication. -/
theorem parallelDegreeDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => parallelDegreeSchedule (q x)) := by
  let n := DirectoryNat.twoPow hq
  apply ((balancedDisjunctionDirectory hq).replicate n).routeInto (highestPassingDirectory hq)
  intro shape layer wire hs _ hw
  exact .copy (hw.mul (n.comp hs))

/-- The mask uses the same coefficient test with a final reversal instead of compression. -/
theorem parallelDegreeMaskDirectory {q : List Bool → ℕ} (hq : UnaryFn q) :
    LayerDirectory (fun x => parallelDegreeMask (q x)) := by
  let n := DirectoryNat.twoPow hq
  have core : LayerDirectory (fun x => ((balancedDisjunction (q x)).replicate (2 ^ q x)).routeInto
      (highestPassingMask (q x)) (fun i => .copy (i * 2 ^ q x))) := by
    apply ((balancedDisjunctionDirectory hq).replicate n).routeInto (highestPassingMaskDirectory hq)
    intro shape layer wire hs _ hw
    exact .copy (hw.mul (n.comp hs))
  apply core.routeInto (LayerDirectory.source n)
  intro shape layer wire hs _ hw
  exact .copy ((n.comp hs).sub (hw.add (DirectoryNat.constant 1)))

end RelativizedClasses
