import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.Augmented.BlockBank
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Sites.AugmentedSite.ReadLocalChoice

/-! # Projection inputs remain the same through the original and sparse branch choices -/

namespace RelativizedClasses

private theorem projectionLiteralInputs {S A : LayerSchedule}
    (hA : A.literalCount = S.literalCount) (input : Fin S.literalCount → Bool) :
    (fun i : Fin A.literalCount => input (i.cast hA)) = fun i => S.contents input 0 i.val := by
  funext i
  have hi : i.val < S.literalCount := (i.cast hA).isLt
  rw [LayerSchedule.contents, dite_eq_left hi]
  exact congrArg input (Fin.ext rfl)

/-- An ordinal below the original projection count returns the registers of the original projection
circuit. -/
theorem augmentedColumn_read_original (S : LayerSchedule)
    (q n b m d base scale size weight ordinal : ℕ)
    (hi : ordinal < (PolynomialSystems.samplingProjectionOrdinal m n d).size)
    (input : Fin S.literalCount → Bool) (wire : ℕ) :
    let T := augmentedProjectionColumnWorker S q n b m d base scale size weight ordinal
    let A := originalProjectionWorker S q n b m d base scale size weight ordinal
    T.contents input T.depth wire = A.contents (fun i => S.contents input 0 i.val) A.depth
      wire := by
  intro T A
  let V := augmentedProjectionColumn S q n b m d base scale size weight ordinal
  have hChoice : V = A := ite_eq_left hi
  let hV := augmentedProjectionColumn_literalCount S q n b m d base scale size weight ordinal
  let hA := originalProjectionWorker_literalCount S q n b m d base scale size weight ordinal
  refine (LayerSchedule.withInputCount_contents_congr V A hChoice S.literalCount hV hA input
    wire).trans ?_
  rw [LayerSchedule.withInputCount_contents, projectionLiteralInputs hA input]

/-- An ordinal after the original projections returns the sparse projection circuit at the shifted
index. -/
theorem augmentedColumn_read_sparse (S : LayerSchedule)
    (q n b m d base scale size weight ordinal : ℕ)
    (hi : (PolynomialSystems.samplingProjectionOrdinal m n d).size ≤ ordinal)
    (input : Fin S.literalCount → Bool) (wire : ℕ) :
    let offset := (PolynomialSystems.samplingProjectionOrdinal m n d).size
    let T := augmentedProjectionColumnWorker S q n b m d base scale size weight ordinal
    let A := sparseProjectionWorker S q n b m d base scale size weight (ordinal - offset)
    T.contents input T.depth wire = A.contents (fun i => S.contents input 0 i.val) A.depth
      wire := by
  intro offset T A
  let V := augmentedProjectionColumn S q n b m d base scale size weight ordinal
  have hChoice : V = A := ite_eq_right (not_lt_of_ge hi)
  let hV := augmentedProjectionColumn_literalCount S q n b m d base scale size weight ordinal
  let hA := sparseProjectionWorker_literalCount S q n b m d base scale size weight
    (ordinal - offset)
  refine (LayerSchedule.withInputCount_contents_congr V A hChoice S.literalCount hV hA input
    wire).trans ?_
  rw [LayerSchedule.withInputCount_contents, projectionLiteralInputs hA input]

end RelativizedClasses
