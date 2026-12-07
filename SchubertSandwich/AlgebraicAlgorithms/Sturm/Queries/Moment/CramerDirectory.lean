import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Moment.Cramer

/-! # The selected Cramer frame has a compact local directory -/

namespace RelativizedClasses

open Complexity

/-- The moment-to-Cramer packing schedule has a polynomial-time directory on the compact row and
matrix fields. -/
theorem sturmMomentCramerDirectory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {q t : List Bool → ℕ} (hq : UnaryFn q) (ht : UnaryFn t)
    {E : List Bool → SturmMomentRegisters} (hE : SturmMomentRegisterDirectory E)
    {matrixBase : List Bool → ℕ} (hBase : DirectoryNat matrixBase) :
    LayerDirectory (fun x => sturmMomentCramer (S x) (q x) (t x) (E x) (matrixBase x)) := by
  let n := DirectoryNat.twoPow hq
  let moments := n.mul n
  let matrix := moments.mul n
  let hWork := sturmMomentSelectDirectory (LayerDirectory.source hS.width) hq ht hE
  have hCarry : LayerDirectory (fun x => sturmMomentCramerFrame (S x) (q x) (t x) (E x)
    (matrixBase x)) :=
    hS.routeCarryAlong hWork matrix (fun _ _ hw => .copy hw)
      (fun hs _ hw => .copy ((hBase.comp hs).add hw))
  exact hCarry.routeInto (LayerDirectory.source (matrix.add moments)) fun hs _ hw =>
    .branch (hw.lt (matrix.comp hs)) (.copy ((hWork.width.comp hs).add hw))
      (.copy (hw.sub (matrix.comp hs)))

end RelativizedClasses
