import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.Construction.PhysicalCramer
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Moment.Dimensions

/-! # Parallel costs of key production and word selection -/

namespace RelativizedClasses

/-- Computing physical keys adds exactly the two address exponents `c + t` and five layers. -/
theorem sturmPhysicalKey_depth (S : LayerSchedule) (q t c m : ℕ) (exponent : ℕ → ℕ → ℕ)
    (expected : SturmExpectedExponent) :
    (sturmPhysicalKey S q t c m exponent expected).depth = S.depth + c + t + 5 := by
  change S.depth + (1 + c) + (1 + 0) + (1 + 0) + (1 + t) + (1 + 0) = _
  omega

/-- The key circuit width is the maximum of the source width, exponent matching workspace and
key-bit assembly workspace. -/
theorem sturmPhysicalKey_width (S : LayerSchedule) (q t c m : ℕ) (exponent : ℕ → ℕ → ℕ)
    (expected : SturmExpectedExponent) :
    (sturmPhysicalKey S q t c m exponent expected).width =
      max (max S.width (2 ^ q * 2 ^ t * 2 ^ c)) (2 ^ q * 2 ^ t * 2 ^ t) := by
  let rows := 2 ^ q * 2 ^ t
  let b := rows * 2 ^ c
  let k := rows * 2 ^ t
  change max (max (max (max (max S.width b) rows) k) k) rows = max (max S.width b) k
  have hB : rows ≤ b := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  have hK : rows ≤ k := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  rw [max_eq_left (hB.trans (le_max_right _ _)), max_eq_left (le_max_right (max S.width b) k),
    max_eq_left (hK.trans (le_max_right _ _))]

/-- The physical key frame adds one copy of the source width to the key circuit's workspace. -/
theorem sturmPhysicalKeyFrame_width (S : LayerSchedule) (q t c m : ℕ) (exponent : ℕ → ℕ → ℕ)
    (expected : SturmExpectedExponent) :
    (sturmPhysicalKeyFrame S q t c m exponent expected).width =
      max (max S.width (2 ^ q * 2 ^ t * 2 ^ c)) (2 ^ q * 2 ^ t * 2 ^ t) + S.width := by
  let W := sturmPhysicalKey (bitSource S.width) q t c m exponent expected
  change max S.width (W.width + S.width) = _
  rw [max_eq_right (Nat.le_add_left _ _)]
  exact congrArg (· + S.width) (sturmPhysicalKey_width (bitSource S.width) q t c m exponent
    expected)

/-- The physical Cramer packing schedule adds exactly `c + 3 * t + 13` layers. -/
theorem sturmPhysicalCramer_depth (S : LayerSchedule) (q t c m : ℕ) (exponent : ℕ → ℕ → ℕ)
    (expected : SturmExpectedExponent) (E : SturmMomentRegisters) (matrixBase : ℕ) :
    (sturmPhysicalCramer S q t c m exponent expected E matrixBase).depth = S.depth + c + 3
      * t + 13 := by
  let W := sturmPhysicalKey (bitSource S.width) q t c m exponent expected
  let F := sturmPhysicalKeyFrame S q t c m exponent expected
  let E' := sturmPhysicalKeyRegisters W.width t E
  refine (sturmMomentCramer_depth F q t E' (W.width + matrixBase)).trans ?_
  change S.depth + (1 + W.depth) + 2 * t + 7 = _
  have hW : W.depth = c + t + 5 := by
    simpa only [show (bitSource S.width).depth = 0 from rfl, Nat.zero_add] using
      sturmPhysicalKey_depth (bitSource S.width) q t c m exponent expected
  omega

/-- The width of the physical Cramer pack accounts for the retained key frame, moment selector and
packed matrix. -/
theorem sturmPhysicalCramer_width (S : LayerSchedule) (q t c m : ℕ) (exponent : ℕ → ℕ → ℕ)
    (expected : SturmExpectedExponent) (E : SturmMomentRegisters) (matrixBase : ℕ) :
    let F := sturmPhysicalKeyFrame S q t c m exponent expected
    (sturmPhysicalCramer S q t c m exponent expected E matrixBase).width =
      max (2 ^ q * 2 ^ t * 2 ^ t + F.width) (2 * ((2 ^ q * 2 ^ q) * 2 ^ t)) + matrixBitWidth q := by
  intro F
  let W := sturmPhysicalKey (bitSource S.width) q t c m exponent expected
  exact sturmMomentCramer_width F q t (sturmPhysicalKeyRegisters W.width t E) (W.width + matrixBase)
end RelativizedClasses
