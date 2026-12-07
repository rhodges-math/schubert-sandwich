import SchubertSandwich.AlgebraicAlgorithms.Algebra.Routing.FlaggedPayloadGather
import SchubertSandwich.PolynomialSystems.Elimination.ExponentialBounds

/-! # Width and depth of the exact stable gather -/

namespace RelativizedClasses

open PolynomialSystems WithinExponent

/-- Rank matching uses the prefix-count depth `q*(2*q + 9)`, the comparison depth `q + 1` and four
other layers. -/
theorem rankMatchingSchedule_depth (q : ℕ) :
    (rankMatchingSchedule q).depth = q * (2 * q + 9) + (q + 1) + 4 := by
  change 0 + (1 + (0 + (1 + (wordSumSchedule q).depth))) +
    (1 + (q + 1)) + (1 + 0) = _
  rw [wordSumSchedule_depth]
  omega

/-- The rank-matching workspace fits in `2^(4*q + 5)` registers. -/
theorem rankMatchingSchedule_width_le (q : ℕ) :
    (rankMatchingSchedule q).width ≤ 2 ^ (4 * q + 5) := by
  let N := 2 ^ q
  have hN : WithinExponent q N := le_rfl
  have hSum : WithinExponent (3 * q + 4) (wordSumSchedule q).width :=
    productSchedule_width_le q
  have hPrefix : WithinExponent (4 * q + 4) (prefixCountSchedule q).width :=
    max_le (hN.mono (by omega)) ((hN.mul hSum).mono (by omega))
  have hS : WithinExponent (4 * q + 5) ((prefixCountSchedule q).width + N) :=
    (hPrefix.add hN).mono (by omega)
  have hM : WithinExponent (4 * q + 5) ((N * N) * 2 ^ (q + 1)) :=
    ((hN.mul hN).mul (show WithinExponent (q + 1) (2 ^ (q + 1)) from le_rfl)).mono (by omega)
  exact max_le (max_le (max_le (hN.mono (by omega)) hS) hM) ((hN.mul hN).mono (by omega))

/-- The payload gather adds rank matching, a balanced selection and routing to the flag schedule for
an additional `q*(2*q + 9) + (q + 1) + q + 8` layers. -/
theorem flaggedPayloadGather_depth (S : LayerSchedule) (q width : ℕ) :
    (flaggedPayloadGather S q width).depth =
      S.depth + q * (2 * q + 9) + (q + 1) + q + 8 := by
  change 0 + (1 + S.depth) + (1 + (rankMatchingSchedule q).depth) + (1 + q) + (1 + 0) = _
  rw [rankMatchingSchedule_depth]
  omega

end RelativizedClasses
