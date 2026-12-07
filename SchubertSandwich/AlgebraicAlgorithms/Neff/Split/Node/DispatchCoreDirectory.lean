import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Node.DispatchCore
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Bounds.ComposedDepth

/-! # Directory and unary depth of the generic indexed dispatch -/

namespace RelativizedClasses

open Complexity

/-- Depth and width directories extend to the padded arms of the dispatch schedule. -/
theorem dispatchPad_directory {A : List Bool → LayerSchedule} (hA : LayerDirectory A)
    {Wb Db : List Bool → ℕ} (hWb : DirectoryNat Wb) (hDb : DirectoryNat Db) :
    LayerDirectory (fun x => dispatchPad (A x) (Wb x) (Db x)) :=
  (hA.holdResults (hDb.sub hA.depth)).zeroExtend (hWb.max hA.width)
    (fun x => le_max_right (Wb x) (A x).width)

/-- **Directory of the indexed dispatch.** The arms form a family over the shape and the
(compactly given) arm index. -/
theorem indexedDispatch_directory {M : List Bool → LayerSchedule}
    {arm : List Bool → ℕ → LayerSchedule} {t Wb Db R : List Bool → ℕ}
    (hM : LayerDirectory M)
    (harm : ∀ {shape : List Bool → List Bool} {block : List Bool → ℕ}, shape ∈ FP →
      DirectoryNat block → LayerDirectory (fun x => arm (shape x) (block x)))
    (ht : UnaryFn t) (hWb : DirectoryNat Wb) (hDb : DirectoryNat Db) (hR : DirectoryNat R) :
    LayerDirectory (fun x => indexedDispatch (M x) (arm x) (t x) (Wb x) (Db x) (R x)) := by
  have h0 : LayerDirectory (fun x => arm x 0) := harm (shape := id) id_mem_FP
    (DirectoryNat.constant 0)
  have hbank : LayerDirectory (fun x => dispatchBank (arm x) (t x) (Wb x) (Db x)) := by
    refine broadcastFamilyDirectory (family := fun x k => dispatchPad (arm x k) (Wb x) (Db x))
      (DirectoryNat.twoPow ht) (dispatchPad_directory h0 hWb hDb) ?_
    intro shape block layer wire hf hb hl hw
    have hp := dispatchPad_directory (harm hf hb) (hWb.comp hf) (hDb.comp hf)
    exact hp.router id_mem_FP hl hw
  refine (hM.parallelPair hbank).routeInto (maskedBankDirectory ht hR) ?_
  intro shape layer wire hf _ hw
  let N := (DirectoryNat.twoPow ht).comp hf
  let Wp := (hWb.max h0.width).comp hf
  let off := hw.sub N
  exact DirectoryGate.branch (hw.lt N) (DirectoryGate.copy hw)
    (DirectoryGate.copy (N.add (((off.mod N).mul Wp).add (off.div N))))

/-- Selecting one of `t` padded arms takes depth `t + 2`. -/
theorem maskedBankSchedule_depth (t R : ℕ) : (maskedBankSchedule t R).depth = t + 2 := by
  change 0 + (1 + t) + (1 + 0) = t + 2
  omega

/-- **Unary depth of the indexed dispatch**, given the common depth bound `Db` of the arms. -/
theorem indexedDispatch_depth_unary {M : List Bool → LayerSchedule}
    {arm : List Bool → ℕ → LayerSchedule} {t Wb Db R : List Bool → ℕ}
    (hM : UnaryFn (fun x => (M x).depth)) (ht : UnaryFn t) (hDb : UnaryFn Db)
    (hD0 : ∀ x, (arm x 0).depth ≤ Db x) :
    UnaryFn (fun x => (indexedDispatch (M x) (arm x) (t x) (Wb x) (Db x) (R x)).depth) := by
  have hpad : UnaryFn (fun x => (dispatchPad (arm x 0) (Wb x) (Db x)).depth) :=
    hDb.of_eq (fun x => by
      change Db x = (arm x 0).depth + (Db x - (arm x 0).depth)
      have := hD0 x
      omega)
  have hbank : UnaryFn (fun x => (dispatchBank (arm x) (t x) (Wb x) (Db x)).depth) :=
    broadcastFamilyDepth_unary (A := fun x k => dispatchPad (arm x k) (Wb x) (Db x)) hpad
  have hpair := parallelPairDepth_unary (A := M)
    (B := fun x => dispatchBank (arm x) (t x) (Wb x) (Db x)) hM hbank
  have hmb : UnaryFn (fun x => (maskedBankSchedule (t x) (R x)).depth) :=
    (ht.add (UnaryFn.const 2)).of_eq (fun x => (maskedBankSchedule_depth (t x) (R x)).symm)
  exact routeIntoDepth_unary hpair hmb _

end RelativizedClasses
