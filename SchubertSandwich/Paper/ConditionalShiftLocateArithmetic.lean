import SchubertSandwich.Paper.ConditionalShiftCube

/-! # Exact rational location in a shifted grid -/

noncomputable section

namespace Sandwich

/-- The scaled numerator for locating a rational coordinate in shift `k`. -/
def shiftedLocateNumerator (p s k : ℕ) (N D : ℤ) : ℤ :=
  N * 2 ^ (p + s) - (k : ℤ) * D

/-- The positive scaled denominator for locating a rational coordinate. -/
def shiftedLocateDenominator (s : ℕ) (D : ℤ) : ℤ :=
  D * 2 ^ s

/-- Euclidean division assigns a shared endpoint to the interval to its right. -/
def shiftedLocateIndex (p s k : ℕ) (N D : ℤ) : ℤ :=
  shiftedLocateNumerator p s k N D / shiftedLocateDenominator s D

/-- The Euclidean remainder gives the offset from the located interval's left endpoint. -/
def shiftedLocateRemainder (p s k : ℕ) (N D : ℤ) : ℤ :=
  shiftedLocateNumerator p s k N D % shiftedLocateDenominator s D

/-- Integer comparisons for a distance of more than `q` margins from both faces. -/
def shiftedLocateMargin (q p s k : ℕ) (N D : ℤ) : Prop :=
  let V := shiftedLocateDenominator s D
  let r := shiftedLocateRemainder p s k N D
  let scale : ℤ := 16 * 2 ^ s
  (q : ℤ) * V < scale * r ∧ (q : ℤ) * V < scale * (V - r)

/-- The radial interval starts at or beyond zero and ends at or before one. -/
def shiftedLocatedRadialFits (p s k : ℕ) (j : ℤ) : Prop :=
  0 ≤ j ∧ (j + 1) * 2 ^ s + k ≤ 2 ^ (p + s)

private theorem shiftedRatio_eq (p s k : ℕ) (N : ℤ) {D : ℤ} (hD : 0 < D) :
    (N : ℝ) / D / targetRadix p - (k : ℝ) / (2 : ℝ) ^ s =
      (shiftedLocateNumerator p s k N D : ℝ) / shiftedLocateDenominator s D := by
  have hDn : (D : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  unfold shiftedLocateNumerator shiftedLocateDenominator targetRadix
  push_cast
  rw [div_inv_eq_mul, pow_add]
  field_simp

/-- The exact signed quotient is the interval index from the paper's floor formula. -/
theorem shiftedLocateIndex_eq (p s k : ℕ) (N : ℤ) {D : ℤ} (hD : 0 < D) :
    shiftedLocateIndex p s k N D =
      shiftedIntervalIndex (targetRadix p) (2 ^ s) k ((N : ℝ) / D) := by
  have hV : 0 ≤ shiftedLocateDenominator s D := by
    unfold shiftedLocateDenominator
    positivity
  unfold shiftedLocateIndex shiftedIntervalIndex
  rw [Nat.cast_pow, Nat.cast_ofNat, shiftedRatio_eq p s k N hD,
    ← Int.toNat_of_nonneg hV, Int.cast_natCast, Int.floor_div_natCast, Int.floor_intCast]

private theorem shiftedLocatedOffset (p s k : ℕ) (N : ℤ) {D : ℤ} (hD : 0 < D) :
    let j := shiftedLocateIndex p s k N D
    let L := shiftedIntervalLeft (targetRadix p) (2 ^ s) k j
    (N : ℝ) / D - L = ((shiftedLocateRemainder p s k N D : ℝ) /
      shiftedLocateDenominator s D) * targetRadix p := by
  dsimp only
  let U := shiftedLocateNumerator p s k N D
  let V := shiftedLocateDenominator s D
  let j := shiftedLocateIndex p s k N D
  let r := shiftedLocateRemainder p s k N D
  have hV : (V : ℝ) ≠ 0 := by
    dsimp [V, shiftedLocateDenominator]
    have hDp : 0 < (D : ℝ) := by exact_mod_cast hD
    positivity
  have h := congrArg (fun z : ℤ => (z : ℝ)) (Int.emod_add_mul_ediv U V)
  push_cast at h
  change (r : ℝ) + V * (j : ℝ) = U at h
  have heq : (r : ℝ) / V = (U : ℝ) / V - (j : ℝ) := by
    apply (div_eq_iff hV).mpr
    rw [sub_mul, div_mul_cancel₀ _ hV, mul_comm (j : ℝ)]
    linarith only [h]
  rw [heq, ← shiftedRatio_eq p s k N hD]
  unfold shiftedIntervalLeft
  rw [Nat.cast_pow, Nat.cast_ofNat]
  have hh : targetRadix p ≠ 0 := (targetRadix_pos _).ne'
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hh]
  ring

/-- The integer remainder comparisons are exactly the strict interior test at the located index. -/
theorem shiftedLocateMargin_iff (q p s k : ℕ) (N : ℤ) {D : ℤ} (hD : 0 < D) :
    shiftedLocateMargin q p s k N D ↔
      shiftedIntervalInterior (targetRadix p) (2 ^ s) k
        (shiftedLocateIndex p s k N D) ((q : ℝ) * shiftedGridMargin (targetRadix p) (2 ^ s))
        ((N : ℝ) / D) := by
  let V := shiftedLocateDenominator s D
  let r := shiftedLocateRemainder p s k N D
  let M : ℝ := 16 * 2 ^ s
  let h := targetRadix p
  let L := shiftedIntervalLeft h (2 ^ s) k (shiftedLocateIndex p s k N D)
  let x := (N : ℝ) / D
  have hV : 0 < (V : ℝ) := by
    dsimp [V, shiftedLocateDenominator]
    have hDp : 0 < (D : ℝ) := by exact_mod_cast hD
    positivity
  have hM : 0 < M := by unfold M; positivity
  have hh : 0 < h := targetRadix_pos _
  have hL : x - L = ((r : ℝ) / V) * h := shiftedLocatedOffset p s k N hD
  have hR : L + h - x = (((V : ℝ) - r) / V) * h := by
    rw [sub_div, div_self hV.ne', sub_mul, one_mul, ← hL]
    ring
  have margin : (q : ℝ) * shiftedGridMargin h (2 ^ s) = ((q : ℝ) / M) * h := by
    simp only [shiftedGridMargin, M, Nat.cast_pow, Nat.cast_ofNat]
    ring
  change ((q : ℤ) * V < 16 * 2 ^ s * r ∧ (q : ℤ) * V < 16 * 2 ^ s * (V - r)) ↔
    L + (q : ℝ) * shiftedGridMargin h (2 ^ s) < x ∧
      x < L + h - (q : ℝ) * shiftedGridMargin h (2 ^ s)
  rw [margin, ← sub_lt_sub_iff_right L, add_sub_cancel_left, hL]
  rw [show x < L + h - (q : ℝ) / M * h ↔ (q : ℝ) / M * h < L + h - x by
    constructor <;> intro hl <;> linarith only [hl]]
  rw [hR, mul_lt_mul_iff_left₀ hh, mul_lt_mul_iff_left₀ hh,
    div_lt_div_iff₀ hM hV, div_lt_div_iff₀ hM hV]
  rw [mul_comm (r : ℝ) M, mul_comm ((V : ℝ) - r) M]
  dsimp only [M]
  exact_mod_cast (Iff.rfl : _ ↔ _)

/-- For a legal shift address, the integral radial guard is precisely the two face bounds. -/
theorem shiftedLocatedRadialFits_iff (p s : ℕ) (k : Fin (2 ^ s)) (j : ℤ) :
    shiftedLocatedRadialFits p s k.val j ↔
      0 ≤ shiftedIntervalLeft (targetRadix p) (2 ^ s) k.val j ∧
        shiftedIntervalLeft (targetRadix p) (2 ^ s) k.val j + targetRadix p ≤ 1 := by
  have hs : 0 < (2 : ℝ) ^ s := by positivity
  have hp : 0 < (2 : ℝ) ^ p := by positivity
  have hk : (k.val : ℝ) < (2 : ℝ) ^ s := by exact_mod_cast k.isLt
  have hlo : 0 ≤ j ↔ 0 ≤ (j : ℝ) + (k.val : ℝ) / (2 : ℝ) ^ s := by
    constructor
    · intro hj
      exact add_nonneg (by exact_mod_cast hj) (by positivity)
    · intro h
      by_contra hn
      have hneg : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
      have hfrac : (k.val : ℝ) / (2 : ℝ) ^ s < 1 :=
        (div_lt_one hs).mpr hk
      linarith only [h, hneg, hfrac]
  have he : (j : ℝ) + 1 + (k.val : ℝ) / (2 : ℝ) ^ s ≤ (2 : ℝ) ^ p ↔
      ((j : ℝ) + 1) * (2 : ℝ) ^ s + k.val ≤ (2 : ℝ) ^ (p + s) := by
    rw [pow_add, ← mul_le_mul_iff_left₀ hs, add_mul, div_mul_cancel₀ _ hs.ne']
  unfold shiftedLocatedRadialFits shiftedIntervalLeft targetRadix
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [mul_nonneg_iff_of_pos_right (inv_pos.mpr hp), ← hlo]
  apply and_congr_right
  intro _
  rw [show
    ((j : ℝ) + (k.val : ℝ) / (2 : ℝ) ^ s) * ((2 : ℝ) ^ p)⁻¹ + ((2 : ℝ) ^ p)⁻¹ =
      ((j : ℝ) + 1 + (k.val : ℝ) / (2 : ℝ) ^ s) * ((2 : ℝ) ^ p)⁻¹ by ring,
    mul_inv_le_iff₀ hp, one_mul, he]
  exact_mod_cast (Iff.rfl : _ ↔ _)

end Sandwich
