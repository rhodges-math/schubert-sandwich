import SchubertSandwich.Encodings.NaturalBinaryOutput
import SchubertSandwich.StrongHardness.ClockBounds
import SchubertSandwich.StrongHardness.IdentityClock
import SchubertSandwich.StrongHardness.UnaryPrinterTotal
import SchubertSandwich.RelativizedClasses.CompositionExactTime

/-! # Fixed polynomial printing clocks

First read the unary input length in linear time, then calculate the
fixed power using its short binary representation. The binary part is
polynomial in the number of digits, so it fits within the linear budget.
-/

namespace StrongHardness

open Complexity RelativizedClasses LinearProgramming Encodings

private theorem wordFn_pow_const {width : List Bool → ℕ} {value : List Bool → ℤ}
    (hw : UnaryFn width) (hv : WordFn width value) (power : ℕ) :
    WordFn width fun z => value z ^ power := by
  induction power with
  | zero => simpa only [pow_zero, Nat.cast_one] using WordFn.ofNat hw (UnaryFn.const 1)
  | succ power ih =>
    simpa only [pow_succ] using ih.mul hv

private theorem clockPowerBits_mem_FP (degree : ℕ) :
    (fun x : List Bool => ((binValLE x + 1) ^ degree).bits) ∈ FP := by
  let width := fun x : List Bool => (degree + 1) * (x.length + 1) + 2
  have hw : UnaryFn width := (((UnaryFn.const (degree + 1)).mul
    ((UnaryFn.length id_mem_FP).add (UnaryFn.const 1))).add (UnaryFn.const 2))
  have hbase : WordFn width (fun z => (binValLE z : ℤ)) := by
    refine mem_FP_of_eq (binaryValue_wordFn hw id_mem_FP (fun z => by
      change z.length ≤ (degree + 1) * (z.length + 1) + 2
      rw [Nat.add_mul, Nat.one_mul]
      omega)) fun z => ?_
    change word (width z) (Nat.fromBitsLE z : ℤ) = word (width z) (binValLE z)
    rw [← LinearProgramming.binValLE_eq_fromBitsLE]
  have hs : WordFn width (fun z => (binValLE z : ℤ) + 1) :=
    hbase.add (WordFn.ofNat hw (UnaryFn.const 1))
  have hpow := wordFn_pow_const hw hs degree
  have hfit (z : List Bool) : Fits (width z) (((binValLE z : ℤ) + 1) ^ degree) := by
    have hb : binValLE z + 1 ≤ 2 ^ z.length := Nat.succ_le_of_lt (binValLE_lt _)
    have he : (binValLE z + 1) ^ degree ≤ 2 ^ (z.length * degree) := by
      rw [pow_mul]
      exact Nat.pow_le_pow_left hb _
    have hlt : z.length * degree < width z - 1 := by
      dsimp only [width]
      rw [Nat.mul_comm z.length degree, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      omega
    have hfinal := he.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt)
    unfold Fits
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast hfinal
  refine mem_FP_of_eq (wordFn_toNat_bits_mem_FP hpow hfit) fun z => ?_
  congr 1

/-- Every positive fixed power of the successor length is time constructible. -/
theorem polynomial_clock_constructible {degree : ℕ} (hd : 0 < degree) :
    TimeConstructible (fun n => (n + 1) ^ degree) := by
  obtain ⟨kf, first, C, hC, hf⟩ := timeConstructible_id.exists_total
  obtain ⟨kg, last, p, hg⟩ := mem_FP_iff_computesInTime_polynomial.mp (clockPowerBits_mem_FP degree)
  obtain ⟨D, hD⟩ := exists_polynomial_bits_le_linear p
  let U := fun n : ℕ => (4 * C + 11 + D) * (n + 1)
  have hclock (x : List Bool) : 4 * (C * (x.length + 1)) + 11 +
      p.eval x.length.bits.length ≤ U x.length := by
    have h11 : 11 ≤ 11 * (x.length + 1) := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left 11 (Nat.succ_le_succ (Nat.zero_le _))
    have hp' := hD x.length
    unfold U
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc]
    omega
  have hp := composition_computesInTime_of_length hf hg hclock
  refine ⟨_, TM.compositionTM first last, 4 * C + 11 + D, by omega, fun n => ?_⟩
  obtain ⟨lastCfg, steps, hs, hrun, hhalt, hout⟩ := hp (List.replicate n true)
  have hs' : steps ≤ U n := by simpa only [List.length_replicate] using hs
  have htime : U n ≤ (4 * C + 11 + D) * ((n + 1) ^ degree + 1) := by
    change (4 * C + 11 + D) * (n + 1) ≤ _
    apply Nat.mul_le_mul_left
    have hbase : n + 1 ≤ (n + 1) ^ degree := by
      simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.succ_le_of_lt hd)
    omega
  refine ⟨steps, hs'.trans htime, lastCfg, hrun, hhalt, ?_⟩
  simpa only [Function.comp_apply, List.length_replicate, id_eq, binValLE_bits] using hout

/-- The polynomial printer clock is compatible with identity-length hard words. -/
theorem polynomialIdentity_hardnessBounds {degree : ℕ} (hd : 0 < degree) :
    HardnessBounds (fun n => (n + 1) ^ degree) id where
  timeConstructible := polynomial_clock_constructible hd
  lengthConstructible := timeConstructible_id
  timeExponential := ⟨degree, fun n => by
    have hn : n + 1 ≤ 2 ^ n := Nat.succ_le_of_lt Nat.lt_two_pow_self
    calc
      _ ≤ (2 ^ n) ^ degree := Nat.pow_le_pow_left hn _
      _ = 2 ^ (degree * n) := by rw [← pow_mul, Nat.mul_comm n degree]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.le_succ _))⟩
  timeLower := fun n => by
    have hb := Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.succ_le_of_lt hd)
    rw [pow_one] at hb
    exact (Nat.le_succ _).trans hb
  lengthLower := fun _ => le_rfl
  lengthPolynomial := ⟨1, 1, fun _ => by simp⟩
  lengthFitsClock := ⟨1, fun n => by
    have hb := Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.succ_le_of_lt hd)
    rw [pow_one] at hb
    simpa only [id_eq, Nat.one_mul] using (Nat.le_succ _).trans hb⟩
  polynomialLength := fun _ _ => rfl

end StrongHardness
