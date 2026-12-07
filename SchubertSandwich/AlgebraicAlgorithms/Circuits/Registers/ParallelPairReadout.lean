import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelPairSchedule
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.PackedTwoRecords

/-! # Consecutive readout from computations on the same literal word -/

namespace RelativizedClasses

/-- Equal-size output records of independent arms form the standard two-word input. -/
theorem LayerSchedule.parallelPair_load {A B : LayerSchedule} (h : B.literalCount = A.literalCount)
    (e : B.resultCount = A.resultCount) (input : Fin A.literalCount → Bool)
    (left right : Fin A.resultCount → Bool)
    (hl : ∀ j, A.circuit.eval input j = left j)
    (hr : ∀ j : Fin B.resultCount, B.circuit.eval (input ∘ Fin.cast h) j = right (j.cast e)) :
    (fun j : Fin (2 * A.resultCount) => (A.parallelPair B).contents input
      (A.parallelPair B).depth j.val) = RelativizedClasses.carryInputs left right := by
  funext i
  unfold RelativizedClasses.carryInputs
  by_cases hi : i.val < A.resultCount
  · rw [dite_eq_left hi]
    let j : Fin A.resultCount := ⟨i.val, hi⟩
    have out := LayerSchedule.parallelPair_left (a := A) (b := B) h input j
    rw [LayerSchedule.eval_eq_contents] at out
    exact out.trans (hl j)
  · rw [dite_eq_right hi]
    let j : Fin B.resultCount := ⟨i.val - A.resultCount, by
      have hh := i.isLt
      rw [e]
      omega⟩
    have addr : i.val = A.resultCount + j.val := by
      change _ = A.resultCount + (i.val - A.resultCount)
      omega
    have out := LayerSchedule.parallelPair_right (a := A) (b := B) h input j
    rw [LayerSchedule.eval_eq_contents] at out
    exact (congrArg ((A.parallelPair B).contents input (A.parallelPair B).depth) addr).trans
      (out.trans (hr j))

end RelativizedClasses