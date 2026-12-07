import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSturm.Arm

/-! # Tests layer: the Sturm arm's shape does not depend on the degrees -/

namespace RelativizedClasses

/-- The determinant bank's shape depends only on word exponent and matrix size. -/
theorem remainderDeterminantBank_shape0 (q S A B j : ℕ) :
    (remainderDeterminantBank q S A B j).shape = (remainderDeterminantBank q S 0 0 0).shape :=
  LayerSchedule.routeInto_shape rfl (LayerSchedule.carryAlong_shape
    (broadcastFamily_shape (LayerSchedule.routeInto_shape rfl rfl _ _) _) _) _ _

/-- The numerator schedule's shape is independent of both input degrees and the row. -/
theorem remainderNumeratorSchedule_shape0 (q S A B j : ℕ) :
    (remainderNumeratorSchedule q S A B j).shape = (remainderNumeratorSchedule q S 0 0 0).shape :=
  LayerSchedule.routeInto_shape
    (LayerSchedule.routeInto_shape (remainderDeterminantBank_shape0 q S A B j) rfl _ _) rfl _ _

/-- The numerator stage has a common shape for all input degrees and row indices. -/
theorem sturmNumeratorStage_shape0 (q S A B j : ℕ) :
    (sturmNumeratorStage q S A B j).shape = (sturmNumeratorStage q S 0 0 0).shape :=
  LayerSchedule.extendWith_shape (remainderNumeratorSchedule_shape0 q S A B j) rfl _ _

/-- The row word circuit has a common shape for all input degrees and row indices. -/
theorem sturmRowWords_shape0 (q S A B j : ℕ) :
    (sturmRowWords q S A B j).shape = (sturmRowWords q S 0 0 0).shape :=
  LayerSchedule.parallelPair_shape (sturmNumeratorStage_shape0 q S A B j)
    (remainderDeterminantBank_shape0 q S A B j)

/-- Each Sturm row arm has the same shape as the arm with zero degree indices. -/
theorem sturmRowArm_shape0 (q S A B j : ℕ) :
    (sturmRowArm q S A B j).shape = (sturmRowArm q S 0 0 0).shape :=
  LayerSchedule.extendWith_shape (sturmRowWords_shape0 q S A B j) rfl _ _

/-- The head arm's shape does not depend on the leading degree index. -/
theorem sturmHeadArm_shape (q m : ℕ) : (sturmHeadArm q m).shape = (sturmHeadArm q 0).shape :=
  LayerSchedule.extendWith_shape (LayerSchedule.extendWith_shape rfl rfl _ _) rfl _ _

/-- The Boolean sign logic has a common shape for all choices of the head and next degrees. -/
theorem sturmLogic_shape (q a b : ℕ) : (sturmLogic q a b).shape = (sturmLogic q 0 0).shape :=
  LayerSchedule.routeInto_shape
    (LayerSchedule.extendWith_shape (LayerSchedule.extendWith_shape (LayerSchedule.extendWith_shape
      (LayerSchedule.extendWith_shape (LayerSchedule.extendWith_shape rfl rfl _ _) rfl _ _) rfl _ _)
        rfl _ _) rfl _ _) rfl _ _

/-- The packed row and head assembly has a common shape for all fixed degree pairs. -/
theorem sturmStage1_shape (q S a b : ℕ) : (sturmStage1 q S a b).shape = (sturmStage1 q S 0
    0).shape :=
  LayerSchedule.parallelPair_shape (broadcastFamily_shape (sturmRowArm_shape0 q S a b 0) _)
    ((sturmHeadArm_shape q (a - b)).trans (sturmHeadArm_shape q (0 - 0)).symm)

/-- The full Sturm arm has the same shape for every input degree pair. -/
theorem sturmArm_shape (q S a b : ℕ) : (sturmArm q S a b).shape = (sturmArm q S 0 0).shape :=
  LayerSchedule.routeInto_shape (sturmStage1_shape q S a b) (sturmLogic_shape q a b) _ _

end RelativizedClasses
