import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.DegreeDispatch
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.ReadBranch.Directory

/-! # Degree dispatch has a compact directory and exact resource bounds -/

namespace RelativizedClasses

open Complexity

/-- Every arm supplies its column map at the requested compact address. -/
def SturmIndexedColumns (columns : List Bool → ℕ → SturmEndpointColumns) : Prop :=
  ∀ {shape : List Bool → List Bool} {arm : List Bool → ℕ},
    shape ∈ FP → DirectoryNat arm → SturmEndpointColumnDirectory (fun x => columns (shape x)
      (arm x))

/-- An individual degree-arm circuit has a polynomial-time directory on compact column and arm
fields. -/
theorem sturmDegreeArmWorkerDirectory {q width base arm : List Bool → ℕ}
    (hq : UnaryFn q) (hw : DirectoryNat width) (hb : DirectoryNat base) (ha : DirectoryNat arm)
    {columns : List Bool → SturmEndpointColumns} (hColumns : SturmEndpointColumnDirectory columns) :
    LayerDirectory (fun x => sturmDegreeArmWorker (q x) (width x) (base x) (fun _ => columns x)
      (arm x)) := by
  let n := DirectoryNat.twoPow hq
  exact SturmProjectionBranch.scheduleDirectory (LayerDirectory.source hw)
    (B := fun x => sturmDegreeArm (q x) (base x) (fun _ => columns x) (arm x)) hq hb
    (ha.div n) (ha.mod n) hColumns

/-- Selecting among all degree arms has a polynomial-time directory on the indexed column family. -/
theorem sturmDegreeDispatchDirectory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {q base : List Bool → ℕ} (hq : UnaryFn q) (hb : DirectoryNat base)
    {columns : List Bool → ℕ → SturmEndpointColumns} (hColumns : SturmIndexedColumns columns) :
    LayerDirectory (fun x => sturmDegreeDispatch (S x) (q x) (base x) (columns x)) := by
  let N := DirectoryNat.twoPow hq
  let arms := DirectoryNat.twoPow (hq.add hq)
  let zero := DirectoryNat.constant 0
  let worker := fun x arm => sturmDegreeArmWorker (q x) (S x).width (base x) (columns x) arm
  have W : LayerDirectory (fun x => worker x 0) :=
    sturmDegreeArmWorkerDirectory hq hS.width hb zero (hColumns id_mem_FP zero)
  have hWorker {shape : List Bool → List Bool} {arm : List Bool → ℕ} (hs : shape ∈ FP)
      (ha : DirectoryNat arm) : LayerDirectory (fun x => worker (shape x) (arm x)) :=
    sturmDegreeArmWorkerDirectory (hq.comp hs) (hS.width.comp hs) (hb.comp hs) ha (hColumns hs ha)
  have hArm : LayerDirectory (fun x => sturmDegreeArmFrame (S x) (q x) (base x) (columns x)) :=
    sturmSharedInputBankDirectory (worker := worker) hS arms W (fun hs ha => hWorker hs ha)
  exact sturmWordDisjunctionDirectory hArm (hq.add hq) N
    (addr := fun x bit arm => arm * (worker x 0).width + bit)
    (fun hs hBit hArmIndex => (hArmIndex.mul (W.width.comp hs)).add hBit)

/-- The dispatcher adds one arm's depth, twice the degree address exponent and three layers. -/
theorem sturmDegreeDispatch_depth (S : LayerSchedule) (q base : ℕ) (columns : ℕ →
    SturmEndpointColumns) :
    (sturmDegreeDispatch S q base columns).depth =
      S.depth + (sturmDegreeArmWorker q S.width base columns 0).depth + (q + q) + 3 := by
  let W := sturmDegreeArmWorker q S.width base columns 0
  change S.depth + (1 + W.depth) + (1 + (q + q)) + (1 + 0) = S.depth + W.depth + (q + q) + 3
  omega

/-- The array of degree-arm workspaces also fits all output reductions. -/
theorem sturmDegreeDispatch_width (S : LayerSchedule) (q base : ℕ) (columns : ℕ →
    SturmEndpointColumns) :
    (sturmDegreeDispatch S q base columns).width =
      2 ^ (q + q) * (sturmDegreeArmWorker q S.width base columns 0).width := by
  let W := sturmDegreeArmWorker q S.width base columns 0
  let A := 2 ^ (q + q)
  have hW : S.width ≤ W.width := W.literalCount_le
  have hN : 2 ^ q ≤ W.width := W.resultCount_le
  have hA : 0 < A := Nat.two_pow_pos _
  have hBig : W.width ≤ A * W.width := Nat.le_mul_of_pos_left _ hA
  change max (max (max S.width (A * W.width)) (2 ^ q * A)) (2 ^ q) = A * W.width
  rw [max_eq_right (hW.trans hBig), max_eq_left (show 2 ^ q * A ≤ A * W.width by
    rw [Nat.mul_comm (2 ^ q) A]
    exact Nat.mul_le_mul_left A hN), max_eq_left (hN.trans hBig)]

end RelativizedClasses
