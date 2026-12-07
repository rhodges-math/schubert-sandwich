import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Signed.WordCapacity
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.ParallelDegreeScan

/-! # Exact zero tests on signed values within a word's capacity -/

namespace RelativizedClasses

/-- A signed integer that fits in the word is zero exactly when its modular representation is
zero. -/
theorem intCast_word_eq_zero {width : ℕ} (hw : 0 < width) {x : ℤ}
    (hx : signedWordFits width x) : (x : ZMod (2 ^ width)) = 0 ↔ x = 0 := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x (2 ^ width)).mp h
    by_cases hk₀ : k = 0
    · simpa only [hk₀, mul_zero] using hk
    have hp : (2 : ℕ) ^ (width - 1) < 2 ^ width := Nat.pow_lt_pow_right (by decide) (by omega)
    have ha : x.natAbs ≤ 2 ^ (width - 1) := by
      rw [← Nat.cast_le (α := ℤ), Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat]
      exact abs_le.mpr ⟨hx.1, hx.2.le⟩
    have hProd := congrArg Int.natAbs hk
    rw [Int.natAbs_mul, Int.natAbs_natCast] at hProd
    have hPos : 0 < k.natAbs := Nat.pos_of_ne_zero (fun h => hk₀ (Int.natAbs_eq_zero.mp h))
    have := Nat.le_mul_of_pos_right (2 ^ width) hPos
    omega
  · intro h
    rw [h, Int.cast_zero]

/-- Some bit is set exactly when the representable integer is nonzero. -/
theorem exists_modularBit_intCast_iff {width : ℕ} (hw : 0 < width) {x : ℤ}
    (hx : signedWordFits width x) :
    (∃ i : Fin width, modularBit (x : ZMod (2 ^ width)) i = true) ↔ x ≠ 0 :=
  (exists_modularBit_iff (x : ZMod (2 ^ width))).trans (not_congr (intCast_word_eq_zero hw hx))

end RelativizedClasses
