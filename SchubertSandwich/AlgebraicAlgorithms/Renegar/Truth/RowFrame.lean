import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.ProjectionFrame
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.PrefixBank
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.AugmentedTruth.CircuitChartDir

/-! # Evaluate preceding truth circuits in parallel on recovered input rows -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- One Boolean value per row is followed by the unchanged chart and literal registers. -/
def qeTruthRowFrame (S : LayerSchedule) (count workspace clock : ℕ)
    (worker : ℕ → LayerSchedule) : LayerSchedule :=
  let B := projectionPrefixBank (bitSource S.width) count 1 workspace clock worker
  qeProjectionFrame S B count 0 S.width

/-- Compute the directory of the padded truth outputs followed by the retained source registers. -/
theorem qeTruthRowFrame_directory {S : List Bool → LayerSchedule} (hS : LayerDirectory S)
    {count workspace clock : List Bool → ℕ}
    (hc : DirectoryNat count) (hw : DirectoryNat workspace) (ht : DirectoryNat clock)
    {worker : List Bool → ℕ → LayerSchedule}
    (hWorker : ∀ {shape : List Bool → List Bool} {i : List Bool → ℕ}, shape ∈ FP →
      DirectoryNat i → LayerDirectory (fun x => worker (shape x) (i x))) :
    LayerDirectory (fun x => qeTruthRowFrame (S x) (count x) (workspace x) (clock x)
      (worker x)) := by
  let hB := projectionPrefixBank_directory (LayerDirectory.source hS.width)
    hc (.constant 1) hw ht hWorker
  exact qeProjectionFrame_directory hS hB hc (.constant 0) hS.width

/-- Read each circuit's truth bit in the prefix and each original register in the suffix. -/
theorem qeTruthRowFrame_read (S : LayerSchedule) {count workspace clock : ℕ}
    (worker : ℕ → LayerSchedule) (input : Fin S.literalCount → Bool)
    (hLiteral : ∀ i, (worker i).literalCount = S.width)
    (hResult : ∀ i : Fin count, (worker i.val).resultCount = 1)
    (hWork : ∀ i, i < max 1 count → (worker i).width ≤ workspace)
    (hClock : ∀ i, i < max 1 count → (worker i).depth ≤ clock) :
    let T := qeTruthRowFrame S count workspace clock worker
    (∀ i : Fin count, T.contents input T.depth i.val =
      (worker i.val).contents (fun j => S.contents input S.depth j.val) (worker i.val).depth 0) ∧
    ∀ j : ℕ, T.contents input T.depth (count + j) = S.contents input S.depth j := by
  intro T
  let F := bitSource S.width
  let B := projectionPrefixBank F count 1 workspace clock worker
  let args : Fin F.literalCount → Bool := fun i => S.contents input S.depth i.val
  have hSize : count ≤ B.width := by
    have h := B.resultCount_le
    change count * 1 ≤ B.width at h
    rwa [Nat.mul_one] at h
  have hCopy : F.contents args 0 = S.contents input S.depth := by
    funext i
    by_cases h : i < S.width
    · exact bitSource_contents args ⟨i, h⟩
    · exact (contents_zero_outside F args 0 i h).trans (contents_zero_outside S input
        S.depth i h).symm
  obtain ⟨hFirst, hKeep⟩ := qeProjectionFrame_read S B count 0 S.width input hSize
  constructor
  · intro i
    have h := projectionPrefixBank_read (S := F) worker args hLiteral hResult hWork hClock i
      (0 : Fin 1)
    have hAt : B.contents args B.depth i.val =
        (worker i.val).contents (fun j => F.contents args 0 j.val) (worker i.val).depth 0 := by
      simpa only [Nat.mul_one, Fin.val_zero, Nat.add_zero] using h
    rw [hCopy] at hAt
    exact (hFirst i).trans hAt
  · intro i
    by_cases hi : i < S.width
    · exact (hKeep ⟨i, hi⟩).trans (congrArg (S.contents input S.depth) (Nat.zero_add i))
    · exact (qeProjectionFrame_padding S B count 0 S.width input (count + i)
        (Nat.add_le_add_left (Nat.le_of_not_gt hi) count)).trans
        (contents_zero_outside S input S.depth i hi).symm

end RelativizedClasses
