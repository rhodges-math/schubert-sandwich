import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.UniformRoundRead
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.PhasedRead

/-! # The variable-depth network and the exact recursively composed network have the same rows -/

namespace RelativizedClasses

/-- The variable-depth network output agrees with the corresponding balanced sign recovery network
on the packed seed. -/
theorem recoveryVariableNetwork_prefix {q slots aux t c m D wordStart levels : ℕ}
    (seed : Fin (2 ^ levels * recoveryMergeFrameWidth q slots aux 0 + aux) → Bool) :
    let frame := fun r => recoveryMergeFrameWidth q slots aux r
    let pair := recoveryNetworkPair q slots aux t c m D wordStart
    let workers := recoveryRoundWorker q slots aux t c m D wordStart levels
    let s := recoveryVariableNetwork q slots aux t c m D wordStart levels
    ∀ r, r ≤ levels → ∀ (i : Fin (recoverySignNetwork q slots aux t c m D wordStart levels
      r).resultCount),
      let N := recoverySignNetwork q slots aux t c m D wordStart levels r
      s.contents seed (recoveryPhaseStart (recoveryWorkerDepth workers) r) i.val =
        N.contents (signMergeNetworkInputs levels aux frame pair r seed) N.depth i.val := by
  intro frame pair workers s r
  induction r with
  | zero =>
    intro _ i N
    change s.contents seed 0 i.val = N.contents _ 0 i.val
    unfold signMergeNetworkInputs
    rfl
  | succ r ih =>
    intro hr i N
    have hR : r < levels := Nat.lt_of_succ_le hr
    let W := workers r
    let P := recoverySignNetwork q slots aux t c m D wordStart levels r
    let old := signMergeNetworkInputs levels aux frame pair r seed
    let start := recoveryPhaseStart (recoveryWorkerDepth workers) r
    let args : Fin W.literalCount → Bool := fun i => s.contents seed start i.val
    let expected : Fin W.literalCount → Bool := fun i => P.contents old P.depth i.val
    have hInput : W.literalCount = P.resultCount := by
      change (recoveryRoundWorker q slots aux t c m D wordStart levels r).literalCount =
        (signMergeNetwork levels aux frame pair r).resultCount
      rw [recoveryRoundWorker_literalCount_eq hR, signMergeNetwork_resultCount]
    have hArgs : args = expected := by
      funext j
      exact ih hR.le (j.cast hInput)
    have hFits : W.width ≤ s.width := recoveryWorkersWidth_le workers hR
    have hStep : s.contents seed (start + 1 + W.depth) = W.contents args W.depth :=
      recoveryWorkerSchedule_phase _ _ hR hFits seed W.depth le_rfl
    have hI : i.val < W.resultCount := i.isLt
    have hOut := recoveryRoundWorker_prefix (q := q) (slots := slots) (aux := aux) (t := t)
      (c := c) (m := m) (D := D) (wordStart := wordStart) hR P old ⟨i.val, hI⟩
    have hNext : recoveryPhaseStart (recoveryWorkerDepth workers) (r + 1) = start + 1 +
      W.depth := by
      rw [recoveryPhaseStart_succ]
      change start + (W.depth + 1) = _
      omega
    rw [hNext, hStep, hArgs]
    exact hOut

end RelativizedClasses
