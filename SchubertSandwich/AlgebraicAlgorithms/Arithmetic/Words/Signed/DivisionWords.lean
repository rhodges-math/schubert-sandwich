
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.ModularWordBits
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Registers.LayerSchedule
import Init.Data.Int.Bitwise.Lemmas

/-! # Sign extension and signed shifts on the modular word representation -/

namespace RelativizedClasses

/-- The bit in the signed extension of an integer. -/
def signedModularBit (value : ℤ) (index : ℕ) : Bool :=
  decide ((value >>> index) % 2 = 1)

private theorem emod_two_pow_ediv_bit (value : ℤ) {width bit : ℕ} (hbit : bit < width) :
    (value % (2 : ℤ) ^ width) / (2 : ℤ) ^ bit % 2 = value / (2 : ℤ) ^ bit % 2 := by
  have hd : (2 : ℤ) ^ width = (2 : ℤ) ^ (width - bit) * (2 : ℤ) ^ bit := by
    rw [← pow_add, Nat.sub_add_cancel hbit.le]
  have he : value % (2 : ℤ) ^ width =
      value + (-(value / (2 : ℤ) ^ width * (2 : ℤ) ^ (width - bit))) * (2 : ℤ) ^ bit := by
    have h := Int.emod_add_ediv_mul value ((2 : ℤ) ^ width)
    calc
      _ = value - (value / (2 : ℤ) ^ width) * (2 : ℤ) ^ width := by omega
      _ = _ := by
        conv => lhs; rhs; rhs; rw [hd]
        ring
  have hm : (2 : ℤ) ∣ (2 : ℤ) ^ (width - bit) := by
    refine ⟨(2 : ℤ) ^ (width - bit - 1), ?_⟩
    rw [← pow_succ']
    congr 1
    omega
  have hf : (-(value / (2 : ℤ) ^ width * (2 : ℤ) ^ (width - bit))) % 2 = 0 :=
    Int.emod_eq_zero_of_dvd (dvd_neg.mpr (dvd_mul_of_dvd_right hm _))
  rw [he, Int.add_mul_ediv_right _ _ (by positivity : (2 : ℤ) ^ bit ≠ 0),
    Int.add_emod, hf, add_zero, Int.emod_emod]

/-- The low signed bits agree with the corresponding bits of the modular word. -/
theorem modularBit_intCast (value : ℤ) {width : ℕ} (i : Fin width) :
    modularBit (value : ZMod (2 ^ width)) i = signedModularBit value i.val := by
  let _ : NeZero (2 ^ width : ℕ) := ⟨by positivity⟩
  let n := (value : ZMod (2 ^ width)).val
  have hn : (n : ℤ) = value % (2 : ℤ) ^ width := by
    have he : ((2 : ℕ) : ℤ) = 2 := rfl
    simpa only [n, Int.natCast_pow, he] using ZMod.val_intCast value (n := 2 ^ width)
  apply Bool.eq_iff_iff.mpr
  simp only [modularBit, Nat.testBit_eq_decide_div_mod_eq, signedModularBit,
    Int.shiftRight_eq_div_pow,
    Int.natCast_pow, decide_eq_true_eq]
  change n / 2 ^ i.val % 2 = 1 ↔ value / (2 : ℤ) ^ i.val % 2 = 1
  have he : (↑(n / 2 ^ i.val % 2) : ℤ) = value / (2 : ℤ) ^ i.val % 2 := by
    rw [Int.natCast_emod, Int.natCast_ediv, Int.natCast_pow, hn]
    exact emod_two_pow_ediv_bit value i.isLt
  rw [← he]
  exact_mod_cast Iff.rfl

private theorem signedModularBit_high {value : ℤ} {w j : ℕ}
    (hlo : -(2 : ℤ) ^ w ≤ value) (hhi : value < (2 : ℤ) ^ w) (hj : w ≤ j) :
    signedModularBit value j = decide (value < 0) := by
  have hmono : (2 : ℤ) ^ w ≤ (2 : ℤ) ^ j := pow_le_pow_right₀ (by norm_num) hj
  rw [signedModularBit, Int.shiftRight_eq_div_pow, Int.natCast_pow]
  change decide (value / (2 : ℤ) ^ j % 2 = 1) = _
  by_cases h : value < 0
  · have hx : 0 ≤ value + (2 : ℤ) ^ j := by omega
    have hy : value + (2 : ℤ) ^ j < (2 : ℤ) ^ j := by omega
    have hd := Int.ediv_eq_zero_of_lt hx hy
    have hp : (2 : ℤ) ^ j ≠ 0 := by positivity
    rw [show value + (2 : ℤ) ^ j = value + 1 * (2 : ℤ) ^ j by rw [one_mul],
      Int.add_mul_ediv_right _ _ hp] at hd
    have hs : value / (2 : ℤ) ^ j = -1 := by omega
    simp [h, hs]
  · have hx : 0 ≤ value := le_of_not_gt h
    have hy : value < (2 : ℤ) ^ j := hhi.trans_le hmono
    simp [h, Int.ediv_eq_zero_of_lt hx hy]

/-- A fitting signed word exposes its sign at its most significant bit. -/
theorem modularBit_sign {value : ℤ} {w : ℕ}
    (hlo : -(2 : ℤ) ^ w ≤ value) (hhi : value < (2 : ℤ) ^ w) :
    modularBit (value : ZMod (2 ^ (w + 1))) (Fin.last w) = decide (value < 0) := by
  rw [modularBit_intCast]
  exact signedModularBit_high hlo hhi le_rfl

/-- A signed right shift reads each shifted address, filling from the sign bit
when the address is outside the word. -/
theorem modularBit_signedRightShift {value : ℤ} {w : ℕ}
    (hlo : -(2 : ℤ) ^ w ≤ value) (hhi : value < (2 : ℤ) ^ w) (shift : ℕ)
    (i : Fin (w + 1)) :
    modularBit ((value >>> shift : ℤ) : ZMod (2 ^ (w + 1))) i =
      modularBit (value : ZMod (2 ^ (w + 1))) ⟨min (shift + i.val) w, by omega⟩ := by
  rw [modularBit_intCast, modularBit_intCast]
  change decide (((value >>> shift) >>> i.val) % 2 = 1) =
    signedModularBit value (min (shift + i.val) w)
  rw [← Int.shiftRight_add]
  change signedModularBit value (shift + i.val) = _
  by_cases h : shift + i.val ≤ w
  · rw [min_eq_left h]
  · rw [min_eq_right (le_of_not_ge h), signedModularBit_high hlo hhi (le_of_not_ge h),
      signedModularBit_high hlo hhi le_rfl]

/-- The constant-depth wire layer for signed right shifts. -/
def signedRightShiftGate (source width shift address : ℕ) : AddressedGate :=
  .copy (source + min (shift + address) (width - 1))

end RelativizedClasses
