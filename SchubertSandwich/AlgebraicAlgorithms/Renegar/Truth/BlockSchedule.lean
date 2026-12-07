import SchubertSandwich.AlgebraicAlgorithms.Renegar.Truth.RowFrame
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedTruth.CircuitBlock

/-! # Compose the previous truth circuit with one quantified block -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Evaluate child profiles in parallel and fold the usable chart rows. -/
def qeBlockTruthSchedule (S : LayerSchedule) (q m n d capacity rows workspace clock : ℕ)
    (universal : Bool) (worker : ℕ → LayerSchedule) : LayerSchedule :=
  let count := samplingTruthFoldRowCount m n d capacity
  let F := qeTruthRowFrame S count workspace clock worker
  chartTruthFoldCircuit F q count (count + rows) (samplingTruthFoldStride m n d)
    (samplingTruthFoldDenominatorBit n d) 0 universal

/-- Combine the row circuit directory with the selected existential or universal fold. -/
theorem qeBlockTruthSchedule_directory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {q m n d capacity rows workspace clock : List Bool → ℕ}
    (hq : UnaryFn q) (hm : DirectoryNat m) (hn : UnaryFn n) (hd : DirectoryNat d)
    (hc : DirectoryNat capacity) (hr : DirectoryNat rows) (hw : DirectoryNat workspace)
    (ht : DirectoryNat clock)
    {universal : List Bool → Bool} (hu : FPPred (fun x => universal x = true))
    {worker : List Bool → ℕ → LayerSchedule}
    (hWorker : ∀ {shape : List Bool → List Bool} {i : List Bool → ℕ}, shape ∈ FP →
      DirectoryNat i → LayerDirectory (fun x => worker (shape x) (i x))) :
    LayerDirectory (fun x => qeBlockTruthSchedule (S x) (q x) (m x) (n x) (d x) (capacity x)
      (rows x) (workspace x) (clock x) (universal x) (worker x)) := by
  let count := (DirectoryNat.samplingShapeOrdinal_size hm hn hd).mul hc
  let F := qeTruthRowFrame_directory hS count hw ht hWorker
  exact samplingTruthFoldCircuit_directory F hq hm hn hd hc (count.add hr) (.constant 0) hu

/-- Fold usable chart truth values to compute the state after eliminating its final block. -/
theorem qeBlockTruthSchedule_exact {blocks : List RealBlock} {block : RealBlock}
    {source : LayerSchedule} {q d capacity rows workspace clock : ℕ}
    (S : BlockState (blocks ++ [block])) (base : Fin (quantifiedVariableCount blocks + 1) → ℝ)
    (hd : 1 < d) (he : Even d) (hDegree : ∀ i, (S.polynomial i).totalDegree ≤ d - 1)
    (hSlots : samplingTruthFoldRowCount S.tests block.2 d capacity ≤ 2 ^ q)
    (truth : (Fin S.tests → SignType) → Bool) (hTruth : S.SignTruth truth)
    (worker : ℕ → LayerSchedule) (input : Fin source.literalCount → Bool)
    (hLiteral : ∀ i, (worker i).literalCount = source.width)
    (hRows : ∀ s : SamplingShape S.tests block.2 d,
      SamplingRecoveredRows (S.lastFiberPolynomials base) s capacity
        (samplingTruthFoldChartRead capacity rows (source.contents input source.depth) s)) :
    let count := samplingTruthFoldRowCount S.tests block.2 d capacity
    let T := qeBlockTruthSchedule source q S.tests block.2 d capacity rows workspace clock
      (samplingTruthFoldUniversal block.1) worker
    (∀ i : Fin count, (worker i.val).resultCount = 1) →
    (∀ i, i < max 1 count → (worker i).width ≤ workspace) →
    (∀ i, i < max 1 count → (worker i).depth ≤ clock) →
    (∀ (s : SamplingShape S.tests block.2 d) (row : Fin capacity),
      let localRead := samplingTruthFoldChartRead capacity rows (source.contents input
        source.depth) s
      let A := worker (samplingTruthFoldRowIndex s row).val
      samplingRecoveredRowUsable S.tests block.2 d localRead row.val = true →
      A.contents (fun i => source.contents input source.depth i.val) A.depth 0 =
        truth (samplingRecoveredInputProfile S.tests block.2 d localRead row.val)) →
    (T.contents input T.depth 0 = true ↔ (S.eliminateLastAugmented d hd he hDegree).truth
      base) := by
  intro count T hResult hWork hClock hValue
  let F := qeTruthRowFrame source count workspace clock worker
  obtain ⟨hVals, hKeep⟩ := qeTruthRowFrame_read source worker input hLiteral hResult hWork hClock
  change ∀ j, F.contents input F.depth (count + j) = source.contents input source.depth j at hKeep
  have hChart (s : SamplingShape S.tests block.2 d) :
      samplingTruthFoldChartRead capacity (count + rows) (F.contents input F.depth) s =
        samplingTruthFoldChartRead capacity rows (source.contents input source.depth) s := by
    funext i
    unfold samplingTruthFoldChartRead
    simpa only [Nat.add_assoc] using hKeep
      (rows + ((samplingShapeOrdinal S.tests block.2 d).index s).val * capacity *
        samplingTruthFoldStride S.tests block.2 d + i)
  apply BlockState.lastFoldCircuit_eq_true (source := F) S base hd he hDegree hSlots truth hTruth
    (count + rows) 0 input
  · intro s
    rw [hChart]
    exact hRows s
  · intro s row
    simp only [Nat.zero_add, hChart]
    intro hUse
    exact (hVals (samplingTruthFoldRowIndex s row)).trans (hValue s row hUse)

end RelativizedClasses
