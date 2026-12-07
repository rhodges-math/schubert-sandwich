import SchubertSandwich.AlgebraicAlgorithms.Renegar.Projection.Augmented.OriginalGramProj
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Moments.SylvesterGramPencilBankSize

/-! # Clock and register bounds for the original Gram circuit -/

namespace RelativizedClasses

open PolynomialSystems

private abbrev W (q : ℕ) : ℕ := 2 ^ q * 2 ^ q

private theorem sturmUnflattenRow_width (S : LayerSchedule) (q base vars count offset : ℕ) :
    (sturmUnflattenRow S q base vars count offset).width = sturmPackedRowWidth q count +
      S.width := by
  change max S.width (sturmPackedRowWidth q count + S.width) = _
  exact max_eq_right (Nat.le_add_left _ _)

/-- The two coefficient rows use exactly two additional routing layers. -/
theorem chartSturmInputRows_depth (S : LayerSchedule) (q base vars count p g : ℕ) :
    (chartSturmInputRows S q base vars count p g).depth = S.depth + 2 := rfl

/-- The determinant and its final column route have cubic depth in the address budget. -/
theorem originalGramProjection_depth_le (S : LayerSchedule) (q vars base rowCount m n k width : ℕ) :
    (originalGramProjection S q vars base rowCount m n k width).depth ≤ S.depth + 338 *
      (q + 1) ^ 3 := by
  let count := base ^ (vars + 1)
  let T := sylvesterGramPencilSchedule q (m + n) base count width
  have hT : T.depth ≤ 336 * (q + 1) ^ 3 :=
    sylvesterGramPencil_depth_le q (m + n) base count width
  have hPos : 0 < (q + 1) ^ 3 := Nat.pow_pos (Nat.succ_pos _)
  change S.depth + (1 + T.depth) + (1 + 0) ≤ _
  omega

end RelativizedClasses
