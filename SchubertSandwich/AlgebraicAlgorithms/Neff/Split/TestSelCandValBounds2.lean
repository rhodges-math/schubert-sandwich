import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelCandValBounds

/-! # Candidate bank: floor inputs and signed fits of the slot registers -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

/-! ## Floors -/

/-- The floor of a scaled fraction fits the target width when its positive denominator is at least
one. -/
theorem floor_abs_le {n e : ℤ} {c W : ℕ} (hc : c ≤ W) (he : 0 < e) (hn : |n| ≤ 2 ^ (W - c)) :
    |⌊(2 : ℚ) ^ c * ((n : ℚ) / (e : ℚ))⌋| ≤ 2 ^ W := by
  have he1 : (1 : ℚ) ≤ e := by exact_mod_cast (show (1 : ℤ) ≤ e by omega)
  have hn' : |(n : ℚ)| ≤ 2 ^ (W - c) := by exact_mod_cast hn
  have hq : |(n : ℚ) / e| ≤ 2 ^ (W - c) := by
    rw [abs_div, abs_of_pos (show (0 : ℚ) < e by linarith)]
    exact (div_le_self (abs_nonneg _) he1).trans hn'
  have hx : |(2 : ℚ) ^ c * ((n : ℚ) / e)| ≤ 2 ^ W := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc (2 : ℚ) ^ c * |(n : ℚ) / e| ≤ 2 ^ c * 2 ^ (W - c) :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ = 2 ^ W := by rw [← pow_add, Nat.add_sub_cancel' hc]
  rw [abs_le] at hx ⊢
  constructor
  · refine Int.le_floor.mpr ?_
    push_cast
    linarith [hx.1]
  · have : (⌊(2 : ℚ) ^ c * ((n : ℚ) / e)⌋ : ℚ) ≤ (2 : ℚ) ^ W := (Int.floor_le _).trans hx.2
    exact_mod_cast this

section Slot

variable {rec : GaussianScaledPolynomial} {P : ℚ[X]} {q d r c w s : ℕ}

/-- Both needed rows are usable exactly when the first determinant is nonzero and the second row
exists. -/
theorem cv6_eq_one_iff : cv6 rec q d r c s = 1 ↔
    ((integerRemainderFrame (cU rec q d r c s) (cV rec q d r c s) (slotJ q d s) (2 * d)).det ≠ 0 ∧
      (slotJ q d s + 1 = d ∨
        (integerRemainderFrame (cU rec q d r c s) (cV rec q d r c s) (slotJ q d s + 1) (2 *
          d)).det ≠ 0)) := by
  unfold cv6 cv0 cv3
  by_cases h1 : (integerRemainderFrame (cU rec q d r c s) (cV rec q d r c s) (slotJ q d s)
    (2 * d)).det = 0 <;>
  by_cases h2 : slotJ q d s + 1 = d <;>
  by_cases h3 : (integerRemainderFrame (cU rec q d r c s) (cV rec q d r c s) (slotJ q d s + 1)
    (2 * d)).det = 0 <;>
  simp [h1, h2, h3]

variable (hd : 2 ≤ d) (hPd : P.natDegree = d) (hP : rec.value = P.map (algebraMap ℚ
    GaussianRational))
  (hdeg : rec.numerator.natDegree ≤ d) (hfit : rec.FitsPrefix (d + 1) w) (hq : candBits d r
    c w < 2 ^ q)
include hd hPd hP hdeg hfit hq

omit hfit hq in
/-- The two shifted components have consecutive degrees `d` and `d - 1`. -/
theorem cU_natDegree : (cU rec q d r c s).natDegree = d ∧ (cV rec q d r c s).natDegree = d - 1 :=
  shiftComp_natDegree (by omega) hPd hP hdeg _ _

omit hfit hq in
/-- Usable consecutive rows give nonzero leading coefficient words in both denominator factors. -/
theorem cv25_nonzero (h6 : cv6 rec q d r c s = 1) : cv2 rec q d r c s ≠ 0 ∧ cv5 rec q d r c s ≠ 0 :=
  int_quotient_denominators_ne_zero (cU rec q d r c s) (cV rec q d r c s) (d := d) (j :=
    slotJ q d s)
    (by omega) (cU_natDegree hd hPd hP hdeg).1 (cU_natDegree hd hPd hP hdeg).2
    (slotJ_succ_le s (by omega)) (cv6_eq_one_iff.mp h6)

omit hq in
/-- The chosen floor numerator and positive denominator both fit the common candidate bound. -/
theorem floor_inputs :
    0 < denVal rec q d r c s ∧ |denVal rec q d r c s| ≤ 2 ^ candNB d r c w ∧
      |numVal rec q d r c s| ≤ 2 ^ candNB d r c w := by
  have hNB : candNB d r c w = 4 * candNbits d r c w + r + 2 * c + 3 * d + w + 8 := rfl
  unfold numVal denVal
  split_ifs with hm
  · refine ⟨cv21_pos (by omega), abs_pow_mono (cv21_bound hfit) (by omega),
      abs_pow_mono (cv20_bound hfit) (by omega)⟩
  · unfold cv18 cv19
    by_cases h6 : cv6 rec q d r c s = 1
    · rw [ite_eq_left h6, ite_eq_left h6]
      obtain ⟨h2, h5⟩ := cv25_nonzero hd hPd hP hdeg h6
      refine ⟨?_, abs_pow_mono (cv17_bound hdeg hfit) (by omega),
        abs_pow_mono (cv16_bound hdeg hfit) (by omega)⟩
      unfold cv17 cv11 cv10
      exact mul_pos (mul_self_pos.mpr (mul_ne_zero h2 h5)) (by positivity)
    · rw [ite_eq_right h6, ite_eq_right h6]
      norm_num
      exact one_le_pow₀ (by norm_num)

/-- The floor operands meet the fixed division bounds, including the precision allowance for the
numerator. -/
theorem floor_spec :
    0 < denVal rec q d r c s ∧ denVal rec q d r c s ≤ 2 ^ candFloorWidth q ∧
      |numVal rec q d r c s| ≤ 2 ^ (candFloorWidth q - c) ∧ c ≤ candFloorWidth q := by
  obtain ⟨hW, -⟩ := candFloorWidth_spec hq
  obtain ⟨h1, h2, h3⟩ := floor_inputs hd hPd hP hdeg hfit
  refine ⟨h1, ?_, abs_pow_mono h3 (by omega), by omega⟩
  exact (le_abs_self _).trans (abs_pow_mono h2 (by omega))

/-- The rounded quotient fits the fixed floor width. -/
theorem cv22_bound : |cv22 rec q d r c s| ≤ 2 ^ candFloorWidth q := by
  obtain ⟨h1, -, h3, h4⟩ := floor_spec hd hPd hP hdeg hfit hq
  exact floor_abs_le h4 h1 h3

omit hd hPd hP hdeg hfit hq in
/-- The magnitude of the lower clamp endpoint fits the radius and clearance exponent minus one. -/
theorem loVal_abs : |loVal r c| ≤ 2 ^ (r + c - 1) := by
  unfold loVal
  rw [abs_neg, abs_of_nonneg (by positivity)]

omit hd hPd hP hdeg hfit hq in
/-- The magnitude of the upper clamp endpoint fits the radius and clearance exponent minus one. -/
theorem hiVal_abs : |hiVal r c| ≤ 2 ^ (r + c - 1) := by
  unfold hiVal
  refine abs_natCast_pow ?_
  calc
    min 1 (r + c) * 2 ^ (r + c - 1) ≤ 1 * 2 ^ (r + c - 1) :=
      Nat.mul_le_mul_right _ (min_le_left _ _)
    _ = _ := one_mul _

omit hd hPd hP hdeg hfit in
/-- The fixed floor width covers the grid clamp endpoint exponent. -/
theorem rc_le_floorWidth : r + c - 1 ≤ candFloorWidth q := by
  obtain ⟨hW, -⟩ := candFloorWidth_spec hq
  unfold candNB at hW
  omega

/-- The lower endpoint comparison fits a signed modular word. -/
theorem fits_cv23 : signedWordFits (2 ^ q) (cv23 rec q d r c s) := by
  have h7 := (candBits_basic hq).1
  have hroom := candFloorWidth_room h7
  refine signedWordFits_of_abs_le (bound := candFloorWidth q + 1) (by omega) ?_
  exact abs_sub_pow (cv22_bound hd hPd hP hdeg hfit hq)
    (abs_pow_mono loVal_abs (rc_le_floorWidth hq))

/-- Clamping below keeps the rounded quotient within the fixed floor width. -/
theorem cv24_bound : |cv24 rec q d r c s| ≤ 2 ^ candFloorWidth q := by
  unfold cv24
  split_ifs
  · exact abs_pow_mono loVal_abs (rc_le_floorWidth hq)
  · exact cv22_bound hd hPd hP hdeg hfit hq

/-- The upper endpoint comparison fits a signed modular word. -/
theorem fits_cv25 : signedWordFits (2 ^ q) (cv25 rec q d r c s) := by
  have h7 := (candBits_basic hq).1
  have hroom := candFloorWidth_room h7
  refine signedWordFits_of_abs_le (bound := candFloorWidth q + 1) (by omega) ?_
  exact abs_sub_pow
    (abs_pow_mono hiVal_abs (rc_le_floorWidth hq))
    (cv24_bound hd hPd hP hdeg hfit hq)

omit hd hPd hP hdeg hfit hq in
/-- The clamped grid value is between the prescribed endpoints. -/
theorem cv26_range : loVal r c ≤ cv26 rec q d r c s ∧ cv26 rec q d r c s ≤ hiVal r c := by
  have hlo : loVal r c < 0 := by unfold loVal; have : (0 : ℤ) < 2 ^ (r + c - 1) := by positivity
                                 omega
  have hhi : 0 ≤ hiVal r c := by unfold hiVal; positivity
  unfold cv26 cv25 cv24 cv23
  split_ifs <;> omega

omit hd hPd hP hdeg hfit hq in
/-- The displacement offset ranges from minus four to four. -/
theorem offVal_range (s : ℕ) : -4 ≤ offVal s ∧ offVal s ≤ 4 := by
  have h5 : s % 16 % 5 < 5 := Nat.mod_lt _ (by norm_num)
  unfold offVal
  split_ifs with h
  · rcases (show s % 16 % 5 = 0 ∨ s % 16 % 5 = 1 by omega) with h0 | h0 <;> rw [h0] <;> norm_num
  · have : (s % 16 % 5 - 2) * 2 ^ 1 ≤ 4 := by rw [pow_one]; omega
    constructor
    · exact le_trans (by norm_num) (Int.natCast_nonneg _)
    · exact_mod_cast this

omit hd hPd hP hdeg hfit hq in
/-- The grid point and both neighbors lie in the evaluation range, with neighbor offsets one and
minus one. -/
theorem cv28_bounds :
    |cv28 rec q d r c s| ≤ 2 ^ (r + c + 3) ∧ |cv29 rec q d r c s| ≤ 2 ^ (r + c + 3) ∧
      |cv30 rec q d r c s| ≤ 2 ^ (r + c + 3) ∧
      cv29 rec q d r c s = cv28 rec q d r c s + 1 ∧ cv30 rec q d r c s = cv28 rec q d r c s
        - 1 := by
  obtain ⟨h1, h2⟩ := cv26_range (rec := rec) (q := q) (d := d) (r := r) (c := c) (s := s)
  obtain ⟨o1, o2⟩ := offVal_range s
  have hT : (1 : ℤ) ≤ 2 ^ (r + c - 1) := one_le_pow₀ (by norm_num)
  have hB : (2 : ℤ) * 2 ^ (r + c - 1) + 5 ≤ 2 ^ (r + c + 3) := by
    rcases Nat.eq_zero_or_pos (r + c) with h0 | h0
    · rw [show r + c - 1 = 0 by omega, show r + c + 3 = 3 by omega]
      norm_num
    · have : (2 : ℤ) ^ (r + c - 1) * 2 ^ 4 ≤ 2 ^ (r + c + 3) := by
        rw [← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
  have hlo : loVal r c = -(2 ^ (r + c - 1)) := rfl
  have hhi := (le_abs_self _).trans (hiVal_abs (r := r) (c := c))
  rw [hlo] at h1
  have e28 : cv28 rec q d r c s = cv26 rec q d r c s + cv26 rec q d r c s + offVal s := rfl
  have e29 : cv29 rec q d r c s = cv28 rec q d r c s + 1 := by unfold cv29; norm_num
  have e30 : cv30 rec q d r c s = cv28 rec q d r c s - 1 := by unfold cv30; ring
  refine ⟨?_, ?_, ?_, e29, e30⟩
  · rw [e28]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [e29, e28]; exact abs_le.mpr ⟨by linarith, by linarith⟩
  · rw [e30, e28]; exact abs_le.mpr ⟨by linarith, by linarith⟩

omit hd hPd hP hq in
/-- The three evaluations at the candidate and its neighbors all fit the evaluation budget. -/
theorem eval_bounds : |cv32 rec q d r c s| ≤ 2 ^ candU2 d r c w ∧ |cv33 rec q d r c s| ≤ 2 ^
    candU2 d r c w ∧
    |cv34 rec q d r c s| ≤ 2 ^ candU2 d r c w := by
  obtain ⟨h28, h29, h30, -, -⟩ := cv28_bounds (rec := rec) (q := q) (d := d) (r := r) (c :=
    c) (s := s)
  exact ⟨evalNumer_bound hdeg hfit h28, evalNumer_bound hdeg hfit h29, evalNumer_bound hdeg
    hfit h30⟩

omit hd hPd hP in
/-- The numerator evaluating the central grid point fits a signed modular word. -/
theorem fits_cv32 : signedWordFits (2 ^ q) (cv32 rec q d r c s) := by
  have := (candBits_basic hq).2.2.2.2
  exact signedWordFits_of_abs_le (by omega) (eval_bounds hdeg hfit).1

omit hd hPd hP in
/-- The product of the central and right evaluation numerators fits a signed modular word. -/
theorem fits_cv35 : signedWordFits (2 ^ q) (cv35 rec q d r c s) := by
  have := (candBits_basic hq).2.2.2.2
  obtain ⟨h32, h33, -⟩ := eval_bounds (s := s) (q := q) hdeg hfit
  exact signedWordFits_of_abs_le (bound := candU2 d r c w + candU2 d r c w) (by omega)
    (abs_mul_pow h32 h33)

omit hd hPd hP in
/-- The product of the central and left evaluation numerators fits a signed modular word. -/
theorem fits_cv36 : signedWordFits (2 ^ q) (cv36 rec q d r c s) := by
  have := (candBits_basic hq).2.2.2.2
  obtain ⟨h32, -, h34⟩ := eval_bounds (s := s) (q := q) hdeg hfit
  exact signedWordFits_of_abs_le (bound := candU2 d r c w + candU2 d r c w) (by omega)
    (abs_mul_pow h32 h34)

omit hd hPd hP in
/-- The determinant of every shifted-component remainder row fits a signed modular word. -/
theorem fits_det (i : ℕ) :
    signedWordFits (2 ^ q) (integerRemainderFrame (cU rec q d r c s) (cV rec q d r c s) i
      (2 * d)).det := by
  have := (candBits_basic hq).2.2.2.1
  exact signedWordFits_of_abs_le (by omega) (cDet_bound hdeg hfit i)

end Slot

end RelativizedClasses
