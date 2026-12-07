import SchubertSandwich.AlgebraicAlgorithms.Algebra.Padded.TreeSchedule
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.LayerDirectory

/-! # Fixed-width address computation for the padded split circuit -/

namespace RelativizedClasses

open Complexity

private theorem binaryTreeNodeAddress_directory {width bits level node bit : List Bool → ℕ}
    (hw : DirectoryNat width) (hb : DirectoryNat bits) (hl : DirectoryNat level)
    (hn : DirectoryNat node) (hi : DirectoryNat bit) :
    DirectoryNat (fun x => binaryTreeNodeAddress (width x) (bits x) (level x) (node x) (bit x)) :=
  DirectoryNat.branch (hl.eq (DirectoryNat.constant 0)) hi
    ((((hn.div (DirectoryNat.constant 2)).mul hw).add ((hn.mod (DirectoryNat.constant 2)).mul
      hb)).add hi)

private theorem binaryTreeRoundRouter {family : List Bool → LayerSchedule}
    (h : LayerDirectory family) :
    DirectoryRouter (fun shape r wire => binaryTreeRoundRoute
      (family shape).width (family shape).literalCount r wire) := by
  intro shape r wire hs hr hw
  let w := h.width.comp hs
  let bits := h.literalCount.comp hs
  let block := hw.div w
  let bit := hw.mod w
  let address := binaryTreeNodeAddress_directory w bits hr block bit
  let inactive := (hr.eq (DirectoryNat.constant 0)).and (block.eq (DirectoryNat.constant 0)).not
  exact .branch (bit.lt bits)
    (.branch inactive (DirectoryGate.constant false) (.copy address))
    (DirectoryGate.constant false)

private theorem binaryTreeSeedDirectory {family : List Bool → LayerSchedule}
    (h : LayerDirectory family) {depth : List Bool → ℕ} (hd : UnaryFn depth) :
    LayerDirectory (fun shape => binaryTreeSeed (family shape) (depth shape)) :=
  ⟨h.literalCount, h.literalCount, DirectoryNat.constant 0, (DirectoryNat.twoPow hd).mul h.width,
    fun _ _ _ => DirectoryGate.constant false⟩

private theorem binaryTreeCoreDirectory {family : List Bool → LayerSchedule}
    (h : LayerDirectory family) {depth : List Bool → ℕ} (hd : UnaryFn depth) :
    LayerDirectory (fun shape => binaryTreeCore (family shape) (depth shape)) :=
  (h.replicate (DirectoryNat.twoPow hd)).repeated (binaryTreeSeedDirectory h hd)
    (DirectoryNat.ofUnary hd) (fun _ => rfl) (binaryTreeRoundRouter h)

/-- The complete binary layer address is a compact calculation in the shape
and the layer and wire numbers. -/
theorem binaryTreeScheduleDirectory {family : List Bool → LayerSchedule}
    (h : LayerDirectory family) {depth : List Bool → ℕ} (hd : UnaryFn depth) :
    LayerDirectory (fun shape => binaryTreeSchedule (family shape) (depth shape)) := by
  let n := DirectoryNat.twoPow hd
  refine (binaryTreeCoreDirectory h hd).routeInto (LayerDirectory.source (n.mul h.literalCount))
    (route := fun shape wire => .copy (binaryTreeNodeAddress (family shape).width
      (family shape).literalCount (depth shape) (wire / (family shape).literalCount)
      (wire % (family shape).literalCount))) ?_
  intro shape layer wire hs _ hw
  let width := h.width.comp hs
  let bits := h.literalCount.comp hs
  exact .copy (binaryTreeNodeAddress_directory width bits ((DirectoryNat.ofUnary hd).comp hs)
    (hw.div bits) (hw.mod bits))

end RelativizedClasses
