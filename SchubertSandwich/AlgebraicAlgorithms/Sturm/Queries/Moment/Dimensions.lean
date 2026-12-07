import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Moment.Cramer

/-! # Exact parallel depth and width for selected Cramer inputs -/

namespace RelativizedClasses

/-- Selecting the moment words adds exactly `2 * t + 5` layers to the source. -/
theorem sturmMomentSelect_depth (S : LayerSchedule) (q t : ℕ) (E : SturmMomentRegisters) :
    (sturmMomentSelect S q t E).depth = S.depth + 2 * t + 5 := by
  change S.depth + (1 + t) + (1 + 0) + (1 + 0) + (1 + t) + (1 + 0) = _
  omega

/-- The moment selector's width is the maximum of its parallel lookup workspace and its packed word
workspace. -/
theorem sturmMomentSelect_width (S : LayerSchedule) (q t : ℕ) (E : SturmMomentRegisters) :
    (sturmMomentSelect S q t E).width =
      max (2 ^ q * 2 ^ t * 2 ^ t + S.width) (2 * ((2 ^ q * 2 ^ q) * 2 ^ t)) := by
  let n := 2 ^ q
  let k := 2 ^ t
  let c := n * k * k + S.width
  let d := n * n * k
  change max (max (max (max (max S.width c) (n * k + S.width)) (2 * d)) d) (n * n) = max c (2 * d)
  have hk : 0 < k := Nat.two_pow_pos _
  have hKeys : n * k + S.width ≤ c :=
    Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hk) _
  have hBits : n * n ≤ d := Nat.le_mul_of_pos_right _ hk
  have hKeep : d ≤ max c (2 * d) := (by omega : d ≤ 2 * d).trans (le_max_right _ _)
  rw [max_eq_right (Nat.le_add_left _ _), max_eq_left hKeys, max_eq_left hKeep,
    max_eq_left (hBits.trans hKeep)]

/-- Preparing the Cramer matrix and selected moments adds exactly `2 * t + 7` layers to the
source. -/
theorem sturmMomentCramer_depth (S : LayerSchedule) (q t : ℕ) (E : SturmMomentRegisters)
    (matrixBase : ℕ) :
    (sturmMomentCramer S q t E matrixBase).depth = S.depth + 2 * t + 7 := by
  let W := sturmMomentSelect (bitSource S.width) q t E
  change S.depth + (1 + W.depth) + (1 + 0) = _
  have hW : W.depth = 2 * t + 5 := by
    simpa only [show (bitSource S.width).depth = 0 from rfl, Nat.zero_add] using
      sturmMomentSelect_depth (bitSource S.width) q t E
  omega

/-- The Cramer pack adds exactly the matrix bit width to the moment selector's workspace. -/
theorem sturmMomentCramer_width (S : LayerSchedule) (q t : ℕ) (E : SturmMomentRegisters)
    (matrixBase : ℕ) :
    (sturmMomentCramer S q t E matrixBase).width =
      max (2 ^ q * 2 ^ t * 2 ^ t + S.width) (2 * ((2 ^ q * 2 ^ q) * 2 ^ t)) + matrixBitWidth q := by
  let W := sturmMomentSelect (bitSource S.width) q t E
  change max (max S.width (W.width + matrixBitWidth q))
    (matrixBitWidth q + 2 ^ q * 2 ^ q) = _
  have hSource : S.width ≤ W.width := W.literalCount_le
  have hResult : 2 ^ q * 2 ^ q ≤ W.width := W.resultCount_le
  rw [max_eq_right (hSource.trans (Nat.le_add_right _ _)),
    max_eq_left (show matrixBitWidth q + 2 ^ q * 2 ^ q ≤ W.width + matrixBitWidth q by omega)]
  exact congrArg (· + matrixBitWidth q) (sturmMomentSelect_width (bitSource S.width) q t E)

end RelativizedClasses
