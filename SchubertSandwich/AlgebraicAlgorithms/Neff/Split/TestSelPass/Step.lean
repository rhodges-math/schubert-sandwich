import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelPass.WordReadout

/-! # Readout of points, slopes, and line inputs -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-! ## Points, slopes and line inputs -/

namespace PassData

variable (D : PassData)

/-- The word bounds used by the arithmetic stages. -/
structure WordFits : Prop where
  q3 : 3 ≤ 2 ^ D.q
  c_lt : D.c < 2 ^ D.q
  rc_lt : D.r + D.c < 2 ^ D.q
  band_lt : 2 * D.band + 1 < 2 ^ (2 ^ D.q)
  den_lt : 2 * passD D.d < 2 ^ (2 ^ D.q)
  k_lt : passK D.d < 2 ^ (2 ^ D.q)
  samples_le : passSamples D.d D.r D.c ≤ 2 ^ D.q

/-- The first point record is the real center fraction. -/
theorem point_zero : D.point 0 = centerFraction D.c D.m := rfl
/-- The second point record is the center shifted by one negative clearance unit. -/
theorem point_one : D.point 1 = D.shift (-1) := rfl
/-- The third point record is the center shifted by one positive clearance unit. -/
theorem point_two : D.point 2 = D.shift 1 := rfl
/-- After the three real points, division and remainder decode the orientation and slope. -/
theorem point_vertex (p : ℕ) : D.point (p + 3) = D.vertex (p / 3) (p % 3) := by
  unfold point
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), Nat.add_sub_cancel]

/-- An addressed shift or range-difference word gives the corresponding bit of that word. -/
theorem seg1_at {k b : ℕ} (hb : b < 2 ^ D.q) : D.seg1 (k * 2 ^ D.q + b) = passWB (D.w1 k) b := by
  unfold seg1
  rw [pdiv hb, pmod hb]

/-- The first word of a real point is its selected center or offset numerator. -/
theorem pointGate_low {q c p j : ℕ} (hp : p ≤ 2) (hj : j < 2 ^ q) :
    passPointGate q c p j = if p = 0 then .copy (scaledPolynomialRecordWidth q + j)
      else if p = 1 then .copy (passB1 q + j) else .copy (passB1 q + 2 ^ q + j) := by
  unfold passPointGate
  rw [ite_eq_left hp, ite_eq_left hj]

/-- The imaginary word of the center and each offset is zero. -/
theorem pointGate_mid {q c p j : ℕ} (hp : p ≤ 2) (h1 : 2 ^ q ≤ j) (h2 : j < 2 * 2 ^ q) :
    passPointGate q c p j = .constant false := by
  unfold passPointGate
  rw [ite_eq_left hp, ite_eq_right (by omega), ite_eq_left h2]

/-- The denominator word of the center and each offset encodes the same power of two. -/
theorem pointGate_den {q c p j : ℕ} (hp : p ≤ 2) (h2 : 2 * 2 ^ q ≤ j) :
    passPointGate q c p j = .constant (decide (j - 2 * 2 ^ q = c)) := by
  unfold passPointGate
  rw [ite_eq_left hp, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- Imaginary and denominator rows of a real point with denominator `2 ^ c`. -/
theorem real_point_bit (hF : D.WordFits) {z : GaussianFraction} (hz : z.imag = 0)
    (hd : z.denominator = 2 ^ D.c) {read : ℕ → Bool} {p j : ℕ} (hp : p ≤ 2) (h1 : 2 ^ D.q ≤ j)
    (hj : j < 3 * 2 ^ D.q) :
    (passPointGate D.q D.c p j).eval read = passRB D.q z j := by
  rw [passRB_eq _ hj, ite_eq_right (by omega)]
  by_cases h2 : j < 2 * 2 ^ D.q
  · rw [pointGate_mid hp h1 h2, ite_eq_left h2, hz, Int.cast_zero, passWB_zero]
    rfl
  · rw [pointGate_den hp (by omega), ite_eq_right h2, hd,
      passWB_intNat (Nat.pow_lt_pow_right (by norm_num) hF.c_lt), Nat.testBit_two_pow]
    exact decide_eq_decide.mpr eq_comm

/-- The routed bits for the first point represent the center fraction. -/
theorem center_bit {read : ℕ → Bool} (hr : D.Reads read (passB2 D.q)) {j : ℕ}
    (hj : j < 3 * 2 ^ D.q) (hF : D.WordFits) :
    (passPointGate D.q D.c 0 j).eval read = passRB D.q (centerFraction D.c D.m) j := by
  by_cases h1 : j < 2 ^ D.q
  · rw [passRB_eq _ hj, ite_eq_left h1, pointGate_low (by norm_num) h1, ite_eq_left rfl]
    exact (hr _ (by pomega)).trans (D.ideal_m h1)
  · exact D.real_point_bit hF rfl rfl (by norm_num) (by omega) hj

/-- The routed bits for either offset point represent its shifted fraction. -/
theorem shift_bit {read : ℕ → Bool} (hr : D.Reads read (passB2 D.q)) {p j : ℕ} (hp1 : 1 ≤ p)
    (hp : p ≤ 2) (hj : j < 3 * 2 ^ D.q) (hF : D.WordFits) :
    (passPointGate D.q D.c p j).eval read = passRB D.q (D.point p) j := by
  have hpt : D.point p = D.shift (if p = 1 then -1 else 1) := by
    rcases (by omega : p = 1 ∨ p = 2) with rfl | rfl <;> rfl
  rw [hpt]
  by_cases h1 : j < 2 ^ D.q
  · rw [passRB_eq _ hj, ite_eq_left h1, pointGate_low hp h1, ite_eq_right (by omega)]
    rcases (by omega : p = 1 ∨ p = 2) with rfl | rfl
    · rw [ite_eq_left rfl]
      show read _ = _
      rw [hr _ (by pomega), D.ideal_seg1 (by omega)]
      unfold seg1
      rw [Nat.div_eq_of_lt h1, Nat.mod_eq_of_lt h1]
      unfold w1 shift
      rw [ite_eq_left rfl, ite_eq_left rfl]
      congr 1
      push_cast
      ring
    · rw [ite_eq_right (by omega)]
      show read _ = _
      rw [hr _ (by pomega), show passB1 D.q + 2 ^ D.q + j = passB1 D.q + (2 ^ D.q + j) by omega,
        D.ideal_seg1 (by omega)]
      unfold seg1
      have e1 : (2 ^ D.q + j) / 2 ^ D.q = 1 := by
        rw [show 2 ^ D.q + j = 1 * 2 ^ D.q + j by ring]
        exact pdiv h1
      have e2 : (2 ^ D.q + j) % 2 ^ D.q = j := by
        rw [show 2 ^ D.q + j = 1 * 2 ^ D.q + j by ring]
        exact pmod h1
      rw [e1, e2]
      unfold w1 shift
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (by omega)]
      congr 1
      push_cast
      ring
  · exact D.real_point_bit hF rfl rfl hp (by omega) hj

/-- The routed bits for a vertex agree with its stored fraction record. -/
theorem vertex_bit {read : ℕ → Bool} (hr : D.Reads read (passB4 D.q)) {p j : ℕ} (hp3 : 3 ≤ p)
    (hp : p < 15) (hj : j < 3 * 2 ^ D.q) :
    (passPointGate D.q D.c p j).eval read = passRB D.q (D.point p) j := by
  obtain ⟨p, rfl⟩ : ∃ p', p = p' + 3 := ⟨p - 3, by omega⟩
  rw [point_vertex]
  unfold passPointGate
  rw [ite_eq_right (by omega), Nat.add_sub_cancel]
  have hlt : p * (3 * 2 ^ D.q) + j < 12 * (3 * 2 ^ D.q) := by
    calc p * (3 * 2 ^ D.q) + j < p * (3 * 2 ^ D.q) + 3 * 2 ^ D.q := by omega
      _ = (p + 1) * (3 * 2 ^ D.q) := by ring
      _ ≤ 12 * (3 * 2 ^ D.q) := Nat.mul_le_mul_right _ (by omega)
  show read _ = _
  rw [hr _ (by pomega), Nat.add_assoc, D.ideal_segV hlt]
  unfold segV
  rw [pdiv hj, pmod hj]

/-- Each valid point route reads the corresponding bit of the addressed fraction. -/
theorem point_bit {read : ℕ → Bool} (hr : D.Reads read (passB4 D.q)) {p j : ℕ} (hp : p < 15)
    (hj : j < 3 * 2 ^ D.q) (hF : D.WordFits) :
    (passPointGate D.q D.c p j).eval read = passRB D.q (D.point p) j := by
  rcases (by omega : p = 0 ∨ (1 ≤ p ∧ p ≤ 2) ∨ 3 ≤ p) with rfl | ⟨h1, h2⟩ | h3
  · exact D.center_bit (hr.mono (by pomega)) hj hF
  · exact D.shift_bit (hr.mono (by pomega)) h1 h2 hj hF
  · exact D.vertex_bit hr h3 hp hj

/-- The slope route gives the corresponding bit of the band slope fraction. -/
theorem slope_bit {read : ℕ → Bool} (hr : D.Reads read (passB2 D.q)) {k j : ℕ}
    (hj : j < 3 * 2 ^ D.q) (hF : D.WordFits) :
    (passSlopeGate D.q D.d k j).eval read = passRB D.q (D.slope k) j := by
  have hb : D.band < 2 ^ (2 ^ D.q) := by have := hF.band_lt; omega
  rw [passRB_eq _ hj]
  unfold passSlopeGate
  by_cases h1 : j < 2 ^ D.q
  · rw [ite_eq_left h1, ite_eq_left h1]
    unfold slope
    by_cases k0 : k = 0
    · rw [ite_eq_left k0, ite_eq_left k0]
      show read _ = _
      rw [hr _ (by pomega), D.ideal_band h1, Int.cast_natCast]
    by_cases k1 : k = 1
    · rw [ite_eq_right k0, ite_eq_left k1, ite_eq_right k0, ite_eq_left k1]
      show read _ = _
      rw [hr _ (by pomega)]
      rw [show passB1 D.q + 2 * 2 ^ D.q + j = passB1 D.q + (2 * 2 ^ D.q + j) by omega,
        D.ideal_seg1 (by omega), seg1_at D h1]
      unfold w1
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
      congr 1
      push_cast
      ring
    rw [ite_eq_right k0, ite_eq_right k1, ite_eq_right k0, ite_eq_right k1,
      show ((2 * (D.band : ℤ) + 1 : ℤ)) = (((2 * D.band + 1 : ℕ) : ℤ)) by push_cast; ring,
      passWB_intNat hF.band_lt]
    by_cases j0 : j = 0
    · rw [ite_eq_left j0, j0, Nat.testBit_zero]
      simp [AddressedGate.eval]
    · rw [ite_eq_right j0]
      show read _ = _
      rw [hr _ (by pomega), D.ideal_band (by omega), passWB_natCast hb]
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [Nat.testBit_add_one, Nat.add_sub_cancel]
      congr 1
      omega
  · rw [ite_eq_right h1, ite_eq_right h1]
    by_cases h2 : j < 2 * 2 ^ D.q
    · rw [ite_eq_left h2, ite_eq_left h2, show (D.slope k).imag = 0 from rfl, Int.cast_zero,
        passWB_zero]
      rfl
    · rw [ite_eq_right h2, ite_eq_right h2]
      show Nat.testBit _ _ = _
      have hden : (D.slope k).denominator = if k = 2 then 2 * passD D.d else passD D.d := rfl
      rw [hden, passWB_intNat (by split_ifs <;> have := hF.den_lt <;> omega)]

/-- The literal `j` of a line gadget reads the node record and two point records. -/
theorem line_bit {read : ℕ → Bool} (hr : D.Reads read (passB4 D.q)) {a b j : ℕ} (ha : a < 15)
    (hb : b < 15) (hj : j < scaledPolynomialRecordWidth D.q + 2 * (3 * 2 ^ D.q))
    (hF : D.WordFits) :
    (passLineGate D.q D.c a b j).eval read =
      lineTestInputs (q := D.q) D.node (D.point a) (D.point b) ⟨j, hj⟩ := by
  unfold lineTestInputs LayerSchedule.carryInputs
  unfold passLineGate
  by_cases h1 : j < scaledPolynomialRecordWidth D.q
  · rw [ite_eq_left h1, dite_eq_left (show j < scaledPolynomialRecordWidth D.q from h1)]
    show read _ = _
    rw [hr _ (by pomega), D.ideal_rec h1]
    exact (bitSource_contents (scaledPolynomialRecordBits D.node) ⟨j, h1⟩).symm
  rw [ite_eq_right h1, dite_eq_right (show ¬ (j < scaledPolynomialRecordWidth D.q) from h1)]
  unfold carryInputs
  by_cases h2 : j < scaledPolynomialRecordWidth D.q + 3 * 2 ^ D.q
  · rw [ite_eq_left h2,
      dite_eq_left (show j - scaledPolynomialRecordWidth D.q < 3 * 2 ^ D.q by omega)]
    exact (D.point_bit hr ha (by omega) hF).trans (passRB_record _ _)
  · rw [ite_eq_right h2,
      dite_eq_right (show ¬ (j - scaledPolynomialRecordWidth D.q < 3 * 2 ^ D.q) by omega)]
    exact (D.point_bit hr hb (by omega) hF).trans (passRB_record _ _)

end PassData

end RelativizedClasses
