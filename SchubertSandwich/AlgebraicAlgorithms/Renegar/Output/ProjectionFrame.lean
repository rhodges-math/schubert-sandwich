import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.LayerDirectory
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks

/-! # Keep the original Boolean literals beside successive projected coefficient banks -/

namespace RelativizedClasses

open Complexity

/-- The front block is the projected coefficient prefix, followed by the retained literals. -/
def qeProjectionFrameGather (width workspace wire : ℕ) : AddressedGate :=
  if wire < width then .copy wire else .copy (workspace + (wire - width))

/-- Run a projection circuit and gather its result prefix beside the retained source interval. -/
def qeProjectionFrame (S worker : LayerSchedule) (width start count : ℕ) : LayerSchedule :=
  let T := S.routeInto (worker.carryAlong count)
    (worker.carryRoute .copy (fun i => .copy (start + i)))
  T.routeInto (bitSource (width + count)) (qeProjectionFrameGather width worker.width)

/-- Compute the circuit and retained-interval routing from compact dimensions. -/
theorem qeProjectionFrame_directory {S worker : List Bool → LayerSchedule}
    (hS : LayerDirectory S) (hWorker : LayerDirectory worker)
    {width start count : List Bool → ℕ} (hw : DirectoryNat width) (hb : DirectoryNat start)
    (hc : DirectoryNat count) :
    LayerDirectory (fun x => qeProjectionFrame (S x) (worker x) (width x) (start x) (count x)) := by
  let A := hS.routeCarryAlong hWorker hc (core := fun _ => AddressedGate.copy)
    (hold := fun x i => .copy (start x + i))
    (fun _ _ hi => .copy hi) (fun hf _ hi => .copy ((hb.comp hf).add hi))
  apply A.routeInto (LayerDirectory.source (hw.add hc))
  intro shape layer wire hf _ hi
  let w := hw.comp hf
  exact .branch (hi.lt w) (.copy hi) (.copy ((hWorker.width.comp hf).add (hi.sub w)))

/-- Read the circuit prefix followed by the selected interval of original registers. -/
theorem qeProjectionFrame_read (S worker : LayerSchedule) (width start count : ℕ)
    (input : Fin S.literalCount → Bool) (hWidth : width ≤ worker.width) :
    let T := qeProjectionFrame S worker width start count
    let args := fun i : Fin worker.literalCount => S.contents input S.depth i.val
    (∀ i : Fin width, T.contents input T.depth i.val = worker.contents args worker.depth i.val) ∧
      ∀ j : Fin count, T.contents input T.depth (width + j.val) =
        S.contents input S.depth (start + j.val) := by
  intro T args
  let hold := fun i => AddressedGate.copy (start + i)
  let F := S.routeInto (worker.carryAlong count) (worker.carryRoute .copy hold)
  let U := bitSource (width + count)
  let route := qeProjectionFrameGather width worker.width
  have hCopy := LayerSchedule.routeCarryAlong_contents S worker count .copy hold input
  change F.contents input F.depth = _ at hCopy
  have hRoute (i : Fin (width + count)) :
      T.contents input T.depth i.val = (route i.val).eval (F.contents input F.depth) := by
    have h := congrFun (LayerSchedule.routeInto_contents F U route input) i.val
    change T.contents input T.depth i.val = _ at h
    exact h.trans (bitSource_contents _ i)
  constructor
  · intro i
    let j : Fin (width + count) := i.castLE (Nat.le_add_right _ _)
    have h := hRoute j
    change T.contents input T.depth i.val = _ at h
    rw [h]
    change (qeProjectionFrameGather width worker.width i.val).eval (F.contents input F.depth) = _
    rw [qeProjectionFrameGather, ite_eq_left i.isLt, AddressedGate.eval, hCopy]
    exact worker.carryAlong_core _ _ (i.isLt.trans_le hWidth)
  · intro i
    let j : Fin (width + count) := ⟨width + i.val, Nat.add_lt_add_left i.isLt _⟩
    have h := hRoute j
    change T.contents input T.depth (width + i.val) = _ at h
    rw [h]
    change (qeProjectionFrameGather width worker.width (width + i.val)).eval (F.contents
      input F.depth) = _
    rw [qeProjectionFrameGather, ite_eq_right (by exact not_lt_of_ge (Nat.le_add_right _ _)),
      Nat.add_sub_cancel_left, AddressedGate.eval, hCopy]
    exact worker.carryAlong_retained _ _ le_rfl i

/-- Every terminal register after the gathered prefix and retained interval is false. -/
theorem qeProjectionFrame_padding (S worker : LayerSchedule) (width start count : ℕ)
    (input : Fin S.literalCount → Bool) (i : ℕ) (hi : width + count ≤ i) :
    let T := qeProjectionFrame S worker width start count
    T.contents input T.depth i = false := by
  intro T
  let hold := fun j => AddressedGate.copy (start + j)
  let F := S.routeInto (worker.carryAlong count) (worker.carryRoute .copy hold)
  let U := bitSource (width + count)
  let route := qeProjectionFrameGather width worker.width
  have h := congrFun (LayerSchedule.routeInto_contents F U route input) i
  change T.contents input T.depth i = _ at h
  rw [h]
  exact contents_zero_outside U _ _ _ (not_lt_of_ge hi)

end RelativizedClasses
