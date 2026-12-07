import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.SharedInputBank
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.LayerSelect

/-! # A parallel projection bank with uniform coefficient-prefix readback -/

namespace RelativizedClasses

open Complexity

/-- Pad each projection circuit to the common register workspace and clock. -/
def projectionPaddedWorker (worker : LayerSchedule) (workspace clock : ℕ) : LayerSchedule :=
  (worker.zeroExtend (max workspace worker.width) (le_max_right _ _)).holdResults (clock -
    worker.depth)

/-- Every projection circuit reads the shared source and returns a single prefix. -/
def projectionPrefixBank (S : LayerSchedule) (count prefixWidth workspace clock : ℕ)
    (worker : ℕ → LayerSchedule) : LayerSchedule :=
  let arm (i : ℕ) := projectionPaddedWorker (worker i) workspace clock
  let B := sturmSharedInputBank S count arm
  B.routeInto (bitSource (count * prefixWidth))
    (fun i => .copy (i / prefixWidth * (arm 0).width + i % prefixWidth))

/-- Uniform circuit directories give a directory for their parallel output prefixes. -/
theorem projectionPrefixBank_directory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {count prefixWidth workspace clock : List Bool → ℕ} {worker : List Bool → ℕ → LayerSchedule}
    (hc : DirectoryNat count) (hp : DirectoryNat prefixWidth) (hw : DirectoryNat workspace)
    (ht : DirectoryNat clock)
    (hWorker : ∀ {shape : List Bool → List Bool} {i : List Bool → ℕ},
      shape ∈ FP → DirectoryNat i → LayerDirectory (fun x => worker (shape x) (i x))) :
    LayerDirectory (fun x => projectionPrefixBank (S x) (count x) (prefixWidth x) (workspace x)
      (clock x)
      (worker x)) := by
  let arm x i := projectionPaddedWorker (worker x i) (workspace x) (clock x)
  have hArm {shape : List Bool → List Bool} {i : List Bool → ℕ}
      (hs : shape ∈ FP) (hi : DirectoryNat i) : LayerDirectory (fun x => arm (shape x) (i x)) := by
    let W := hWorker hs hi
    exact (W.zeroExtend ((hw.comp hs).max W.width) (fun _ => le_max_right _ _)).holdResults
      ((ht.comp hs).sub W.depth)
  let h0 := hArm id_mem_FP (.constant 0)
  let B := sturmSharedInputBankDirectory (worker := arm) hS hc h0 hArm
  apply B.routeInto (LayerDirectory.source (hc.mul hp))
  intro shape layer wire hs _ hi
  let w := hp.comp hs
  exact .copy (((hi.div w).mul (h0.width.comp hs)).add (hi.mod w))

private theorem projectionPaddedWorker_eval (W : LayerSchedule) (workspace clock : ℕ)
    (input : Fin W.literalCount → Bool) (bit : Fin W.resultCount) :
    (projectionPaddedWorker W workspace clock).circuit.eval input bit =
      W.contents input W.depth bit.val := by
  let U := projectionPaddedWorker W workspace clock
  let V := W.zeroExtend (max workspace W.width) (le_max_right _ _)
  refine (U.eval_eq_contents input bit).trans ?_
  exact (LayerSchedule.contents_holdResults V (clock - W.depth) input bit _ le_rfl).trans
    (congrFun (W.contents_zeroExtend _ _ input W.depth) bit.val)

/-- Each row reads the corresponding circuit's prefix. Clock and workspace padding preserve all such
bits. -/
theorem projectionPrefixBank_read {S : LayerSchedule} {count prefixWidth workspace clock : ℕ}
    (worker : ℕ → LayerSchedule) (input : Fin S.literalCount → Bool)
    (hLiteral : ∀ i, (worker i).literalCount = S.width)
    (hResult : ∀ i : Fin count, (worker i.val).resultCount = prefixWidth)
    (hWidth : ∀ i : ℕ, i < max 1 count → (worker i).width ≤ workspace)
    (hDepth : ∀ i : ℕ, i < max 1 count → (worker i).depth ≤ clock)
    (row : Fin count) (bit : Fin prefixWidth) :
    let T := projectionPrefixBank S count prefixWidth workspace clock worker
    T.contents input T.depth (row.val * prefixWidth + bit.val) =
      (worker row.val).contents (fun i => S.contents input S.depth i.val) (worker row.val).depth
        bit.val := by
  intro T
  let arm (i : ℕ) := projectionPaddedWorker (worker i) workspace clock
  let B := sturmSharedInputBank S count arm
  let U := bitSource (count * prefixWidth)
  let j : Fin U.literalCount := ⟨row.val * prefixWidth + bit.val, block_address_lt row bit⟩
  let route (i : ℕ) := AddressedGate.copy (i / prefixWidth * (arm 0).width + i % prefixWidth)
  have h := congrFun (LayerSchedule.routeInto_contents B U route input) j.val
  change T.contents input T.depth j.val = _ at h
  change T.contents input T.depth j.val = _
  rw [h, bitSource_contents _ j]
  change B.contents input B.depth (j.val / prefixWidth * (arm 0).width + j.val % prefixWidth) = _
  rw [show j.val / prefixWidth = row.val from block_address_div row bit,
    show j.val % prefixWidth = bit.val from block_address_mod row bit]
  let b : Fin (worker row.val).resultCount := Fin.cast (hResult row).symm bit
  have hw (i : ℕ) (hi : i < max 1 count) : (arm i).width = workspace := max_eq_left (hWidth i hi)
  have ht (i : ℕ) (hi : i < max 1 count) : (arm i).depth = clock := Nat.add_sub_of_le (hDepth i hi)
  have h0 : 0 < max 1 count := Nat.zero_lt_one.trans_le (le_max_left _ _)
  exact (sturmSharedInputBank_read S arm hLiteral
    (fun i => (hw i.val (i.isLt.trans_le (le_max_right _ _))).trans (hw 0 h0).symm)
    (fun i => (ht i.val (i.isLt.trans_le (le_max_right _ _))).trans (ht 0 h0).symm) input
      row b).trans
      (projectionPaddedWorker_eval (worker row.val) workspace clock (fun i => S.contents input
        S.depth i.val) b)

/-- The parallel bank charges the common clock once and adds the two routing layers. -/
theorem projectionPrefixBank_depth (S : LayerSchedule) (count width workspace clock : ℕ)
    (worker : ℕ → LayerSchedule) (hClock : (worker 0).depth ≤ clock) :
    (projectionPrefixBank S count width workspace clock worker).depth = S.depth + (clock + 2) := by
  have h : (projectionPaddedWorker (worker 0) workspace clock).depth = clock :=
    Nat.add_sub_of_le hClock
  change S.depth + (1 + (projectionPaddedWorker (worker 0) workspace clock).depth) + (1 + 0) = _
  rw [h]
  omega

end RelativizedClasses
