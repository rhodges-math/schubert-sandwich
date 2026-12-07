import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.DegreeDispatchDirectory

/-! # A query bank shares the previous projection row across sparse query IDs -/

namespace RelativizedClasses

open Complexity

/-- One output word per padded sparse-query address. -/
def sturmQueryWordBank (S : LayerSchedule) (q t base : ℕ)
    (columns : ℕ → ℕ → SturmEndpointColumns) : LayerSchedule :=
  sturmSharedInputBank S (2 ^ t) (fun j => sturmDegreeDispatch (bitSource S.width) q base
    (columns j))

/-- Each resident low word is the result of its own query's exact degree dispatch. -/
theorem sturmQueryWordBank_read (S : LayerSchedule) (q t base : ℕ)
    (columns : ℕ → ℕ → SturmEndpointColumns) (input : Fin S.literalCount → Bool)
    (query : Fin (2 ^ t)) (bit : Fin (2 ^ q)) :
    let T := sturmQueryWordBank S q t base columns
    let W := sturmDegreeDispatch (bitSource S.width) q base (columns 0)
    T.contents input T.depth (query.val * W.width + bit.val) =
      (sturmDegreeDispatch (bitSource S.width) q base (columns query.val)).circuit.eval
        (fun i => S.contents input S.depth i.val) bit := by
  intro T W
  let source := bitSource S.width
  let worker := fun j => sturmDegreeDispatch source q base (columns j)
  have hWidth (j : Fin (2 ^ t)) : (worker j.val).width = (worker 0).width := by
    unfold worker
    rw [sturmDegreeDispatch_width, sturmDegreeDispatch_width]
    exact congrArg (fun k => 2 ^ (q + q) * k)
      (((sturmDegreeArm q base (columns j.val) 0).schedule_dimensions
        (sturmDegreeArm q base (columns 0) 0) rfl (bitSource source.width)).1)
  have hDepth (j : Fin (2 ^ t)) : (worker j.val).depth = (worker 0).depth := by
    unfold worker
    rw [sturmDegreeDispatch_depth, sturmDegreeDispatch_depth]
    exact congrArg (fun k => source.depth + k + (q + q) + 3)
      (((sturmDegreeArm q base (columns j.val) 0).schedule_dimensions
        (sturmDegreeArm q base (columns 0) 0) rfl (bitSource source.width)).2)
  exact sturmSharedInputBank_read S worker (fun _ => rfl) hWidth hDepth input query bit

/-- Both the sparse query address and its degree arm may vary across requests. -/
def SturmIndexedQueryColumns (columns : List Bool → ℕ → ℕ → SturmEndpointColumns) : Prop :=
  ∀ {shape : List Bool → List Bool} {query arm : List Bool → ℕ},
    shape ∈ FP → DirectoryNat query → DirectoryNat arm →
      SturmEndpointColumnDirectory (fun x => columns (shape x) (query x) (arm x))

private theorem sturmIndexedQueryColumns_apply {columns : List Bool → ℕ → ℕ → SturmEndpointColumns}
    (h : SturmIndexedQueryColumns columns) {shape : List Bool → List Bool} {query : List Bool → ℕ}
    (hs : shape ∈ FP) (hq : DirectoryNat query) :
    SturmIndexedColumns (fun x => columns (shape x) (query x)) := by
  intro outer arm ho ha
  exact h (mem_FP_comp ho hs) (hq.comp ho) ha

/-- The parallel bank of query words has a polynomial-time directory on the indexed endpoint
columns. -/
theorem sturmQueryWordBankDirectory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {q t base : List Bool → ℕ} (hq : UnaryFn q) (ht : UnaryFn t) (hb : DirectoryNat base)
    {columns : List Bool → ℕ → ℕ → SturmEndpointColumns} (hColumns : SturmIndexedQueryColumns
      columns) :
    LayerDirectory (fun x => sturmQueryWordBank (S x) (q x) (t x) (base x) (columns x)) := by
  let zero := DirectoryNat.constant 0
  let worker := fun x j => sturmDegreeDispatch (bitSource (S x).width) (q x) (base x) (columns x j)
  have h0 : LayerDirectory (fun x => worker x 0) :=
    sturmDegreeDispatchDirectory (LayerDirectory.source hS.width) hq hb
      (sturmIndexedQueryColumns_apply hColumns id_mem_FP zero)
  have hWorker {shape : List Bool → List Bool} {query : List Bool → ℕ}
      (hs : shape ∈ FP) (hj : DirectoryNat query) : LayerDirectory (fun x => worker (shape x)
        (query x)) :=
    sturmDegreeDispatchDirectory (LayerDirectory.source (hS.width.comp hs)) (hq.comp hs)
      (hb.comp hs)
      (sturmIndexedQueryColumns_apply hColumns hs hj)
  exact sturmSharedInputBankDirectory (worker := worker) hS (DirectoryNat.twoPow ht) h0
    (fun hs hj => hWorker hs hj)

end RelativizedClasses
