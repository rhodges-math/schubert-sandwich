import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Moment.Match
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.BitTests

/-! # Compact operands for the packed sparse-query match test -/

namespace RelativizedClasses

open Complexity

/-- The moment router reads row metadata and query words by compact addresses. -/
structure SturmMomentRegisterDirectory (E : List Bool → SturmMomentRegisters) : Prop where
  active : SturmBitAddress (fun x => (E x).active)
  queryBit : ∀ {shape : List Bool → List Bool} {row bit : List Bool → ℕ},
    shape ∈ FP → DirectoryNat row → DirectoryNat bit →
      DirectoryNat (fun x => (E (shape x)).queryBit (row x) (bit x))
  wordBit : ∀ {shape : List Bool → List Bool} {query bit : List Bool → ℕ},
    shape ∈ FP → DirectoryNat query → DirectoryNat bit →
      DirectoryNat (fun x => (E (shape x)).wordBit (query x) (bit x))

/-- The row-to-query matching frame has a polynomial-time directory on the moment register
layout. -/
theorem sturmMomentMatchDirectory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {q t : List Bool → ℕ} (hq : UnaryFn q) (ht : UnaryFn t)
    {E : List Bool → SturmMomentRegisters} (hE : SturmMomentRegisterDirectory E) :
    LayerDirectory (fun x => sturmMomentMatchFrame (S x) (q x) (t x) (E x)) := by
  let rows := DirectoryNat.twoPow hq
  let size := DirectoryNat.twoPow ht
  let count := rows.mul size
  let K := (balancedDisjunctionDirectory ht).replicate count
  have hWork : LayerDirectory (fun x => sturmMomentMismatchFrame (S x) (q x) (t x) (E x)) := by
    apply hS.routeCarryAlong K hS.width
    · intro shape layer wire hs _ hw
      let Q := size.comp hs
      let slot := hw.div Q
      let row := slot.div Q
      let query := slot.mod Q
      let bit := hw.mod Q
      let cap := (DirectoryNat.ofUnary ht).comp hs
      let addr := hE.queryBit hs row bit
      exact .branch (bit.lt cap) (.branch (query.testBit bit) (.neg addr) (.copy addr))
        (.branch (bit.eq cap) (.neg (hE.active hs row)) (DirectoryGate.constant false))
    · exact fun _ _ hw => .copy hw
  apply hWork.routeInto (LayerDirectory.source (count.add hS.width))
  intro shape layer wire hs _ hw
  let edge := count.comp hs
  exact .branch (hw.lt edge) (.neg (hw.mul (size.comp hs)))
    (.copy ((K.width.comp hs).add (hw.sub edge)))

end RelativizedClasses
