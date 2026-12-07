import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.RecoveredChart.Bank
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.WorkerBounds

/-! # A single compact clock for all charts in a recovered bank -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- The bank adds the common chart clock and four routing layers to the source depth. -/
theorem qeRecoveredChartBank_depth (S : LayerSchedule) (m n d rowStart workspace clock : ℕ)
    (hClock : (qeRecoveredChartWorker (bitSource S.width) m n d rowStart 0).depth ≤ clock) :
    (qeRecoveredChartBank S m n d rowStart workspace clock).depth = S.depth + (clock + 4) := by
  let charts := (samplingShapeOrdinal m n d).size
  let packet := qeRecoveredChartPacketWidth m n d
  let A := bitSource S.width
  let W := qeRecoveredChartWorker A m n d rowStart
  let B := projectionPrefixBank A charts packet workspace clock W
  have hB : B.depth = clock + 2 := (projectionPrefixBank_depth A charts packet workspace clock
    W hClock).trans
    (Nat.zero_add _)
  change (qeProjectionFrame S B (charts * packet) 0 S.width).depth = _
  change S.depth + (1 + B.depth) + (1 + 0) = _
  omega

/-- Choose a shared workspace and unary clock for the chart circuits and certify the bank. -/
theorem qeRecoveredChartBank_uniform {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    (hDepth : UnaryFn fun x => (S x).depth)
    {m n d rowStart : List Bool → ℕ} (hm : DirectoryNat m) (hn : UnaryFn n) (hd : DirectoryNat d)
    (hRow : DirectoryNat rowStart) :
    ∃ workspace clock : List Bool → ℕ,
      let bank x := qeRecoveredChartBank (S x) (m x) (n x) (d x) (rowStart x) (workspace x)
        (clock x)
      DirectoryNat workspace ∧ UnaryFn clock ∧ LayerDirectory bank ∧ UnaryFn (fun x =>
        (bank x).depth) ∧
      ∀ x j, j < max 1 (samplingShapeOrdinal (m x) (n x) (d x)).size →
        let W := qeRecoveredChartWorker (bitSource (S x).width) (m x) (n x) (d x) (rowStart x) j
        W.width ≤ workspace x ∧ W.depth ≤ clock x := by
  let charts := DirectoryNat.samplingShapeOrdinal_size hm hn hd
  let W x j := qeRecoveredChartWorker (bitSource (S x).width) (m x) (n x) (d x) (rowStart x) j
  let hA := LayerDirectory.source (hS.width.comp pairFst_mem_FP)
  let hM := hm.comp pairFst_mem_FP
  let hN := hn.comp pairFst_mem_FP
  let hD := hd.comp pairFst_mem_FP
  let hBase := hRow.comp pairFst_mem_FP
  let hOrdinal := DirectoryNat.read pairSnd_mem_FP
  have hW : LayerDirectory (fun x => W (pairFst x) (Nat.fromBitsLE (pairSnd x))) :=
    qeRecoveredChartWorker_directory hA hM hN hD hBase hOrdinal
  have hT : UnaryFn (fun x => (W (pairFst x) (Nat.fromBitsLE (pairSnd x))).depth) :=
    qeRecoveredChartWorker_depth_unary hA (UnaryFn.const 0) hM hN hD hBase hOrdinal
  obtain ⟨ws, hWs, hWidths⟩ := LayerDirectory.worker_workspace (worker := W) hW charts.size_unary
  obtain ⟨clock, hClock, hTimes⟩ := unaryWorkerField_bound
    (field := fun x i => (W x i).depth) hT charts.size_unary
  let workspace x := 2 ^ ws x
  have hWorkspace : DirectoryNat workspace := DirectoryNat.twoPow hWs
  have hBound (x : List Bool) (j : ℕ) (hj : j < max 1 (samplingShapeOrdinal (m x) (n x)
    (d x)).size) :
      (W x j).width ≤ workspace x ∧ (W x j).depth ≤ clock x := by
    have h : max 1 (samplingShapeOrdinal (m x) (n x) (d x)).size ≤
          2 ^ (samplingShapeOrdinal (m x) (n x) (d x)).size.size :=
      max_le (Nat.one_le_of_lt (Nat.two_pow_pos _)) (Nat.lt_size_self _).le
    exact ⟨hWidths x j (hj.trans_le h), hTimes x j (hj.trans_le h)⟩
  refine ⟨workspace, clock, hWorkspace, hClock,
    qeRecoveredChartBank_directory hS hm hn hd hRow hWorkspace (DirectoryNat.ofUnary hClock),
      ?_, hBound⟩
  apply (hDepth.add (hClock.add (.const 4))).of_eq
  intro x
  exact (qeRecoveredChartBank_depth (S x) (m x) (n x) (d x) (rowStart x) (workspace x) (clock x)
    (hBound x 0 (lt_max_of_lt_left (by decide : 0 < 1))).2).symm

end RelativizedClasses
