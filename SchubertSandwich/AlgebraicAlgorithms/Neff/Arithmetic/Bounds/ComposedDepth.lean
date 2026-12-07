import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Bounds.Depth
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelPairSchedule
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.SumFromRecords
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Padded.TreeSchedule

/-! # Unary depth bounds for the routing and batching of splitting circuits -/

namespace RelativizedClasses

open Complexity

/-- A single static routing layer precedes its second stage. -/
theorem routeIntoDepth_unary {A B : List Bool → LayerSchedule}
    (hA : UnaryFn (fun x => (A x).depth)) (hB : UnaryFn (fun x => (B x).depth))
    (route : List Bool → ℕ → AddressedGate) :
    UnaryFn (fun x => ((A x).routeInto (B x) (route x)).depth) :=
  hA.add ((UnaryFn.const 1).add hB)

/-- The slower independent arm determines the simultaneous padding period. -/
theorem parallelPair_depth (A B : LayerSchedule) :
    (A.parallelPair B).depth = 2 + max A.depth B.depth := by
  change (0 + (1 + (A.depth + (max A.depth B.depth - A.depth)))) + (1 + 0) = _
  have h := Nat.add_sub_of_le (le_max_left A.depth B.depth)
  rw [h]
  omega

/-- Two independent schedules retain unary depth. -/
theorem parallelPairDepth_unary {A B : List Bool → LayerSchedule}
    (hA : UnaryFn (fun x => (A x).depth)) (hB : UnaryFn (fun x => (B x).depth)) :
    UnaryFn (fun x => ((A x).parallelPair (B x)).depth) :=
  ((UnaryFn.const 2).add (hA.max hB)).of_eq (fun x => (parallelPair_depth (A x) (B x)).symm)

/-- Broadcasting an arbitrary number of arms adds one route to the common depth. -/
theorem broadcastFamilyDepth_unary {A : List Bool → ℕ → LayerSchedule}
    {blocks : List Bool → ℕ} (h : UnaryFn (fun x => (A x 0).depth)) :
    UnaryFn (fun x => (broadcastFamily (A x) (blocks x)).depth) :=
  (UnaryFn.const 0).add ((UnaryFn.const 1).add h)

/-- The Gaussian array sum uses a complete product tree and two disjoint addition trees. -/
theorem gaussianSumFromRecordsDepth_unary {q t : List Bool → ℕ} (hq : UnaryFn q) (ht : UnaryFn t) :
    UnaryFn (fun x => (gaussianSumFromRecords (q x) (t x)).depth) := by
  let c := UnaryFn.const
  let rows := (c 0).add ((c 1).add (wordProductBankDepth_unary hq ht))
  let sum := (rows.add ((c 1).add (wordSumDepth_unary hq))).add ((c 1).add (c 0))
  exact ((c 0).add ((c 1).add sum)).add ((c 1).add (c 0))

/-- The tree uses one routed split in each round and a final consecutive readout. -/
theorem binaryTreeScheduleDepth_unary {A : List Bool → LayerSchedule}
    (hA : UnaryFn (fun x => (A x).depth)) {rounds : List Bool → ℕ} (hr : UnaryFn rounds) :
    UnaryFn (fun x => (binaryTreeSchedule (A x) (rounds x)).depth) :=
  ((UnaryFn.const 0).add (hr.mul (hA.add (UnaryFn.const 1)))).add ((UnaryFn.const 1).add
    (UnaryFn.const 0))

end RelativizedClasses
