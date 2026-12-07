import SchubertSandwich.AlgebraicAlgorithms.Renegar.Truth.QuantifiedStep

/-! # Infer synchronized parallel work areas for each truth stage -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- The truth-row bank adds its common circuit clock and four routing layers. -/
theorem qeTruthRowFrame_depth (S : LayerSchedule) (count workspace clock : ℕ)
    (worker : ℕ → LayerSchedule) (hClock : (worker 0).depth ≤ clock) :
    (qeTruthRowFrame S count workspace clock worker).depth = S.depth + (clock + 4) := by
  let A := bitSource S.width
  let B := projectionPrefixBank A count 1 workspace clock worker
  have hB : B.depth = clock + 2 :=
    (projectionPrefixBank_depth A count 1 workspace clock worker hClock).trans (Nat.zero_add _)
  change S.depth + (1 + B.depth) + (1 + 0) = _
  omega

/-- Add the common truth clock, fold and routing depth to the chart recovery clock. -/
theorem qeQuantifiedTruthStep_depth (previous : LayerSchedule) (q m next n d kept
    chartWorkspace chartClock truthWorkspace truthClock : ℕ) (universal : Bool)
    (hClock : (qeQuantifiedChild previous (qeQuantifiedTruthFrame m next n d kept chartWorkspace
      chartClock)
      m next n d kept 0).depth ≤ truthClock) :
    (qeQuantifiedTruthStep previous q m next n d kept chartWorkspace chartClock truthWorkspace
      truthClock
      universal).depth =
      (qeQuantifiedTruthFrame m next n d kept chartWorkspace chartClock).depth + truthClock
        + q + 10 := by
  let F := qeQuantifiedTruthFrame m next n d kept chartWorkspace chartClock
  let slots := recoveryChartSlots n d
  let count := samplingTruthFoldRowCount m n d slots
  let W := qeQuantifiedChild previous F m next n d kept
  let U := qeTruthRowFrame F count truthWorkspace truthClock W
  have hU : U.depth = F.depth + (truthClock + 4) := qeTruthRowFrame_depth F count truthWorkspace
    truthClock W hClock
  change (chartTruthFoldCircuit U q count (count + 0) (samplingTruthFoldStride m n d)
    (samplingTruthFoldDenominatorBit n d) 0 universal).depth + (1 + 0) = _
  rw [chartTruthFoldCircuit_depth]
  change U.depth + q + 5 + (1 + 0) = F.depth + truthClock + q + 10
  omega

/-- Choose shared unary clocks and workspaces for chart recovery and all child truth runs. -/
theorem qeQuantifiedTruthStep_uniform {previous : List Bool → LayerSchedule}
    (hPrevious : LayerDirectory previous) (hPrevDepth : UnaryFn (fun x => (previous x).depth))
    {q m next n d kept : List Bool → ℕ} (hq : UnaryFn q) (hm : DirectoryNat m) (hNext
      : DirectoryNat next)
    (hn : UnaryFn n) (hd : DirectoryNat d) (hKept : DirectoryNat kept)
    {universal : List Bool → Bool} (hUniversal : FPPred (fun x => universal x = true)) :
    ∃ chartWorkspace chartClock truthWorkspace truthClock : List Bool → ℕ,
      let S x := qeQuantifiedTruthSource (next x) (kept x)
      let F x := qeQuantifiedTruthFrame (m x) (next x) (n x) (d x) (kept x) (chartWorkspace x)
        (chartClock x)
      let T x := qeQuantifiedTruthStep (previous x) (q x) (m x) (next x) (n x) (d x)
        (kept x) (chartWorkspace x) (chartClock x) (truthWorkspace x) (truthClock x) (universal x)
      LayerDirectory T ∧ UnaryFn (fun x => (T x).depth) ∧
      (∀ x i, i < max 1 (samplingShapeOrdinal (m x) (n x) (d x)).size →
        let A := qeRecoveredChartWorker (bitSource (S x).width) (m x) (n x) (d x) 0 i
        A.width ≤ chartWorkspace x ∧ A.depth ≤ chartClock x) ∧
      (∀ x i, i < max 1 (samplingTruthFoldRowCount (m x) (n x) (d x) (recoveryChartSlots
        (n x) (d x))) →
        let B := qeQuantifiedChild (previous x) (F x) (m x) (next x) (n x) (d x) (kept x) i
        B.width ≤ truthWorkspace x ∧ B.depth ≤ truthClock x) := by
  obtain ⟨cw, ct, hCW, hCT, hFrame, hFTime, hChart⟩ := qeRecoveredChartBank_uniform
    (qeQuantifiedTruthInput_directory hNext hKept) (UnaryFn.const 0) hm hn hd (.constant 0)
  let F x := qeQuantifiedTruthFrame (m x) (next x) (n x) (d x) (kept x) (cw x) (ct x)
  let W x := qeQuantifiedChild (previous x) (F x) (m x) (next x) (n x) (d x) (kept x)
  have hW : LayerDirectory (fun x => W (pairFst x) (Nat.fromBitsLE (pairSnd x))) :=
    qeQuantifiedChild_directory (hPrevious.comp pairFst_mem_FP) (hFrame.comp pairFst_mem_FP)
      (hm.comp pairFst_mem_FP) (hNext.comp pairFst_mem_FP) (hn.comp pairFst_mem_FP) (hd.comp
        pairFst_mem_FP)
      (hKept.comp pairFst_mem_FP) (DirectoryNat.read pairSnd_mem_FP)
  let hSlots := (DirectoryNat.constant 3).max (DirectoryNat.sampleFactorBound_field hn hd)
  let hCount := (DirectoryNat.samplingShapeOrdinal_size hm hn hd).mul hSlots
  obtain ⟨w, hw, hWithin⟩ := LayerDirectory.worker_workspace (worker := W) hW hCount.size_unary
  let tw x := 2 ^ w x
  let tt x := 2 + (previous x).depth
  have hTW : DirectoryNat tw := DirectoryNat.twoPow hw
  have hTT : UnaryFn tt := (UnaryFn.const 2).add hPrevDepth
  have hChild (x : List Bool) (i : ℕ)
      (hi : i < max 1 (samplingTruthFoldRowCount (m x) (n x) (d x) (recoveryChartSlots
        (n x) (d x)))) :
      (W x i).width ≤ tw x ∧ (W x i).depth ≤ tt x := by
    let count := samplingTruthFoldRowCount (m x) (n x) (d x) (recoveryChartSlots (n x) (d x))
    have hCount' : max 1 count ≤ 2 ^ count.size :=
      max_le (Nat.one_le_of_lt (Nat.two_pow_pos _)) (Nat.lt_size_self _).le
    refine ⟨hWithin x i (hi.trans_le hCount'), ?_⟩
    change 0 + (1 + 0) + (1 + (previous x).depth) ≤ 2 + (previous x).depth
    omega
  refine ⟨cw, ct, tw, tt, qeQuantifiedTruthStep_directory hPrevious hq hm hNext hn hd hKept hCW
    (DirectoryNat.ofUnary hCT) hTW (DirectoryNat.ofUnary hTT) hUniversal, ?_, hChart, hChild⟩
  apply (((hFTime.add hTT).add hq).add (.const 10)).of_eq
  intro x
  exact (qeQuantifiedTruthStep_depth (previous x) (q x) (m x) (next x) (n x) (d x) (kept x)
    (cw x) (ct x) (tw x) (tt x) (universal x)
    (hChild x 0 (lt_max_of_lt_left (by decide : 0 < 1))).2).symm

end RelativizedClasses
