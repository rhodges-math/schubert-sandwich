import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.LayerDispatch
import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Dispatch.Select

/-! # The guarded parallel bank returns the unique selected circuit's output -/

namespace RelativizedClasses

private theorem neffMaskedLayerArm_read {sourceWidth payload : ℕ} {worker : LayerSchedule}
    (accept : AddressedGate) (input : Fin sourceWidth → Bool) (hResult : worker.resultCount
      = payload)
    (i : Fin payload) :
    let S := neffMaskedLayerArm sourceWidth payload worker accept
    let read := (bitSource sourceWidth).contents input 0
    S.contents input S.depth i.val =
      (worker.contents (fun j => read j.val) worker.depth i.val && accept.eval read) := by
  intro S read
  let A := bitSource sourceWidth
  let hold := fun _ : ℕ => accept
  let P := A.routeInto (worker.carryAlong 1) (worker.carryRoute .copy hold)
  let route := fun j : ℕ => AddressedGate.conj j worker.width
  have hRoute := congrFun (LayerSchedule.routeInto_contents P (bitSource payload) route input) i.val
  change S.contents input S.depth i.val = _ at hRoute
  rw [hRoute, bitSource_contents]
  change (P.contents input P.depth i.val && P.contents input P.depth worker.width) = _
  have hCore : i.val < worker.width := i.isLt.trans_le (hResult ▸ worker.resultCount_le)
  have h := LayerSchedule.routeCarryAlong_contents A worker 1 .copy hold input
  change P.contents input P.depth = _ at h
  rw [h, LayerSchedule.carryAlong_core _ _ _ hCore,
    show worker.width = worker.width + (0 : Fin 1).val by simp,
    LayerSchedule.carryAlong_retained _ _ _ le_rfl (0 : Fin 1)]
  rfl

private theorem neffPaddedLayerArm_eval {sourceWidth payload workspace clock : ℕ}
    {worker : LayerSchedule} (accept : AddressedGate) (input : Fin sourceWidth → Bool)
    (hResult : worker.resultCount = payload) (i : Fin payload) :
    let F := neffPaddedLayerArm sourceWidth payload workspace clock worker accept
    let read := (bitSource sourceWidth).contents input 0
    F.circuit.eval input i =
      (worker.contents (fun j => read j.val) worker.depth i.val && accept.eval read) := by
  intro F read
  let W := neffMaskedLayerArm sourceWidth payload worker accept
  let P := W.zeroExtend (max workspace W.width) (le_max_right _ _)
  refine (F.eval_eq_contents input i).trans ?_
  change (P.holdResults (clock - W.depth)).contents input (P.depth + (clock - W.depth)) i.val = _
  rw [LayerSchedule.contents_holdResults P (clock - W.depth) input i _ le_rfl]
  exact (congrFun (W.contents_zeroExtend _ _ input W.depth) i.val).trans
    (neffMaskedLayerArm_read accept input hResult i)

/-- Every slot has the same clock. Only the selected circuit's guarded output is nonzero. -/
theorem neffLayerDispatch_eval {S : LayerSchedule} {e payload workspace clock : ℕ}
    (worker : ℕ → LayerSchedule) (accept : ℕ → AddressedGate)
    (input : Fin S.literalCount → Bool) (selected : Fin (2 ^ e))
    (hAccept : ∀ slot : Fin (2 ^ e), (accept slot.val).eval (S.contents input S.depth) =
      decide (slot = selected))
    (hResult : ∀ slot : Fin (2 ^ e), (worker slot.val).resultCount = payload)
    (hWorkspace : ∀ slot : Fin (2 ^ e), (neffMaskedLayerArm S.width payload (worker slot.val)
      (accept slot.val)).width ≤ workspace)
    (hClock : ∀ slot : Fin (2 ^ e), (neffMaskedLayerArm S.width payload (worker slot.val)
      (accept slot.val)).depth ≤ clock)
    (i : Fin payload) :
    let T := neffLayerDispatch S e payload workspace clock worker accept
    T.circuit.eval input i =
      (worker selected.val).contents (fun j => S.contents input S.depth j.val)
        (worker selected.val).depth i.val := by
  intro T
  let arm (j : ℕ) := neffPaddedLayerArm S.width payload workspace clock (worker j) (accept j)
  let B := sturmSharedInputBank S (2 ^ e) arm
  let src := S.contents input S.depth
  let z : Fin (2 ^ e) := 0
  have hw (j : Fin (2 ^ e)) : (arm j.val).width = workspace := max_eq_left (hWorkspace j)
  have ht (j : Fin (2 ^ e)) : (arm j.val).depth = clock := Nat.add_sub_of_le (hClock j)
  have hRead (j : Fin (2 ^ e)) :
      B.contents input B.depth (j.val * (arm 0).width + i.val) =
        ((worker j.val).contents (fun k => src k.val) (worker j.val).depth i.val && decide (j
          = selected)) := by
    have h := sturmSharedInputBank_read S arm (fun _ => rfl) (fun j => (hw j).trans (hw z).symm)
      (fun j => (ht j).trans (ht z).symm) input j i
    change B.contents input B.depth _ = _ at h
    refine h.trans ((neffPaddedLayerArm_eval (workspace := workspace) (clock := clock)
      (accept j.val)
      (fun k => src k.val) (hResult j) i).trans ?_)
    rw [neffProjectionDispatch_sourceContents, hAccept j]
  refine (sturmWordDisjunction_eval B e payload (fun bit j => j * (arm 0).width + bit) input
    i).trans ?_
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj⟩
    rw [hRead j, Bool.and_eq_true_iff, decide_eq_true_eq] at hj
    exact hj.2 ▸ hj.1
  · intro h
    refine ⟨selected, (hRead selected).trans ?_⟩
    have he : (worker selected.val).contents (fun k => src k.val) (worker selected.val).depth
      i.val = true := h
    rw [he]
    simp

end RelativizedClasses
