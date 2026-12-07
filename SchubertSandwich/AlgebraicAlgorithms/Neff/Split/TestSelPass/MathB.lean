import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelPass.MathA

/-! # Tests selection, pass block: the triangle words and the cone counts -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial
open scoped Polynomial

namespace PassData

variable (D : PassData)

/-! ## Edges -/

/-- The first triangle edge starts at the center. -/
theorem edgeA0 (τ : ℕ) : passEdgeA (3 * τ) = 0 := by
  unfold passEdgeA; rw [ite_eq_left (by omega)]
/-- The first triangle edge ends at the second vertex. -/
theorem edgeB0 (τ : ℕ) : passEdgeB (3 * τ) = passTriB τ := by
  unfold passEdgeB; rw [ite_eq_left (by omega)]; congr 1; omega
/-- The second triangle edge starts at the second vertex. -/
theorem edgeA1 (τ : ℕ) : passEdgeA (3 * τ + 1) = passTriB τ := by
  unfold passEdgeA; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega
/-- The second triangle edge ends at the third vertex. -/
theorem edgeB1 (τ : ℕ) : passEdgeB (3 * τ + 1) = passTriC τ := by
  unfold passEdgeB; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; congr 1; omega
/-- The last triangle edge starts at the third vertex. -/
theorem edgeA2 (τ : ℕ) : passEdgeA (3 * τ + 2) = passTriC τ := by
  unfold passEdgeA; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; congr 1; omega
/-- The last triangle edge returns to the center. -/
theorem edgeB2 (τ : ℕ) : passEdgeB (3 * τ + 2) = 0 := by
  unfold passEdgeB; rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The side of triangle `τ`. -/
def side (τ : ℕ) : Bool := decide (τ % 2 = 1)

/-- The second vertex uses horizontal and vertical orientation flags of opposite signs. -/
theorem triB_value (hd : 1 ≤ D.d) {τ : ℕ} (hτ : τ < 6) :
    (D.point (passTriB τ)).value =
      rationalSplitVertex (side τ) (!side τ) D.x D.R (D.sv (τ / 2)) := by
  have e : passTriB τ = (3 * (τ % 2 + 1) + τ / 2) + 3 := by unfold passTriB; omega
  rw [e, point_vertex, show (3 * (τ % 2 + 1) + τ / 2) / 3 = τ % 2 + 1 by omega,
    show (3 * (τ % 2 + 1) + τ / 2) % 3 = τ / 2 by omega, D.vertex_value hd (by omega)]
  unfold side
  rcases Nat.mod_two_eq_zero_or_one τ with h | h <;> simp [h]

/-- The third vertex uses matching horizontal and vertical orientation flags. -/
theorem triC_value (hd : 1 ≤ D.d) {τ : ℕ} (hτ : τ < 6) :
    (D.point (passTriC τ)).value =
      rationalSplitVertex (side τ) (side τ) D.x D.R (D.sv (τ / 2)) := by
  have e : passTriC τ = (9 * (τ % 2) + τ / 2) + 3 := by unfold passTriC; omega
  rw [e, point_vertex, show (9 * (τ % 2) + τ / 2) / 3 = 3 * (τ % 2) by omega,
    show (9 * (τ % 2) + τ / 2) % 3 = τ / 2 by omega, D.vertex_value hd (by omega)]
  unfold side
  rcases Nat.mod_two_eq_zero_or_one τ with h | h <;> simp [h]

/-! ## Triangle words -/

/-- The integer triangle count of triangle `τ`. -/
noncomputable def Tv (τ : ℕ) : ℤ :=
  (((D.varVal (3 * τ) 1 : ℤ) - D.varVal (3 * τ) 0) +
    ((D.varVal (3 * τ + 1) 1 : ℤ) - D.varVal (3 * τ + 1) 0)) +
    ((D.varVal (3 * τ + 2) 1 : ℤ) - D.varVal (3 * τ + 2) 0)

/-- The triangle word is the modular encoding of the signed variation sum. -/
theorem tw_eq (τ : ℕ) : D.tw τ = ((D.Tv τ : ℤ) : PassWord D.q) := by
  unfold tw l2 l1 vw Tv
  rw [ite_eq_left (show (3 * τ) % 3 = 0 by omega), ite_eq_right (show ¬ (3 * τ + 1) % 3
    = 0 by omega),
    ite_eq_right (show ¬ (3 * τ + 2) % 3 = 0 by omega)]
  push_cast
  ring

/-- At a valid triangle address, the signed variation sum is twice the contour count. -/
theorem Tv_eq (hd : 1 ≤ D.d) {τ : ℕ} (hτ : τ < 6) :
    D.Tv τ = rationalTriangleTwiceCount D.node.value ⟨D.x, 0⟩
      (rationalSplitVertex (side τ) (!side τ) D.x D.R (D.sv (τ / 2)))
      (rationalSplitVertex (side τ) (side τ) D.x D.R (D.sv (τ / 2))) := by
  unfold Tv varVal rationalTriangleTwiceCount
  rw [edgeA0, edgeB0, edgeA1, edgeB1, edgeA2, edgeB2, point_zero, center_value,
    D.triB_value hd hτ, D.triC_value hd hτ]
  simp only [Nat.cast_one, Nat.cast_zero]

/-- An endpoint variation count is at most the degree plus two. -/
theorem varVal_le (hdeg : D.node.value.natDegree = D.d) (β t : ℕ) : D.varVal β t ≤ D.d + 2 := by
  have := passContourVariation_le D.node.value (D.point (passEdgeA β)).value
    (D.point (passEdgeB β)).value (t : ℚ)
  unfold varVal
  omega

/-- The triangle variation sum has magnitude at most three times the degree plus two. -/
theorem Tv_abs (hdeg : D.node.value.natDegree = D.d) (τ : ℕ) : |D.Tv τ| ≤ 3 * (D.d + 2) := by
  have h1 := D.varVal_le hdeg (3 * τ) 1
  have h2 := D.varVal_le hdeg (3 * τ) 0
  have h3 := D.varVal_le hdeg (3 * τ + 1) 1
  have h4 := D.varVal_le hdeg (3 * τ + 1) 0
  have h5 := D.varVal_le hdeg (3 * τ + 2) 1
  have h6 := D.varVal_le hdeg (3 * τ + 2) 0
  unfold Tv
  rw [abs_le]
  constructor <;> omega

/-- The register file is wide enough for every signed word of the pass block. -/
structure Wide : Prop where
  fits : D.WordFits
  d_pos : 1 ≤ D.d
  big : D.r + D.c + 4 * D.d + 11 < 2 ^ D.q

/-- The pass width includes every signed integer within the combined parameter bound. -/
theorem Wide.signed {D : PassData} (hW : D.Wide) {z : ℤ}
    (hz : |z| ≤ 2 ^ (D.r + D.c + 4 * D.d + 9)) : signedWordFits (2 ^ D.q) z :=
  signedWordFits_of_abs_le (by have := hW.big; omega) hz

/-- The pass width puts a bounded natural strictly below the modular word modulus. -/
theorem Wide.lt_word {D : PassData} (hW : D.Wide) {n : ℕ}
    (hn : n ≤ 2 ^ (D.r + D.c + 4 * D.d + 9)) : n < 2 ^ (2 ^ D.q) :=
  lt_of_le_of_lt hn (Nat.pow_lt_pow_right (by norm_num) (by have := hW.big; omega))

/-- The worst triangle variation magnitude fits the combined parameter bound. -/
theorem three_le_pow (D : PassData) : 3 * (D.d + 2) ≤ 2 ^ (D.r + D.c + 4 * D.d + 9) := by
  have h1 : D.d < 2 ^ D.d := Nat.lt_two_pow_self
  have h2 : 2 ^ (D.d + 3) ≤ 2 ^ (D.r + D.c + 4 * D.d + 9) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (D.d + 3) = 2 ^ D.d * 8 := by rw [pow_add]; norm_num
  omega

/-- Reading the last bit of a fitting signed word detects a negative integer. -/
theorem sign_bit {D : PassData} (hW : D.Wide) {z : ℤ}
    (hz : |z| ≤ 2 ^ (D.r + D.c + 4 * D.d + 9)) :
    passWB ((z : ℤ) : PassWord D.q) (2 ^ D.q - 1) = decide (z < 0) :=
  passBit_sign (hW.signed hz)

/-- The first count guard tests nonnegativity of the signed triangle variation. -/
theorem g_eq (hW : D.Wide) (hdeg : D.node.value.natDegree = D.d) (τ : ℕ) :
    D.g τ = decide (0 ≤ D.Tv τ) := by
  have hT : |D.Tv τ| ≤ 2 ^ (D.r + D.c + 4 * D.d + 9) := by
    have := D.three_le_pow
    have := D.Tv_abs hdeg τ
    exact this.trans (by exact_mod_cast ‹3 * (D.d + 2) ≤ _›)
  unfold g
  rw [D.tw_eq, sign_bit hW hT]
  by_cases h : D.Tv τ < 0
  · rw [decide_eq_true h, decide_eq_false (not_le.mpr h)]; rfl
  · rw [decide_eq_false h, decide_eq_true (not_lt.mp h)]; rfl

/-- For a nonnegative variation sum, the unsigned triangle word has its exact natural value. -/
theorem tw_val (hW : D.Wide) (hdeg : D.node.value.natDegree = D.d) {τ : ℕ} (h0 : 0 ≤ D.Tv τ) :
    (D.tw τ).val = (D.Tv τ).toNat := by
  have hle : (D.Tv τ).toNat ≤ 2 ^ (D.r + D.c + 4 * D.d + 9) := by
    have := D.three_le_pow
    have := D.Tv_abs hdeg τ
    rw [abs_of_nonneg h0] at this
    omega
  have e : D.tw τ = (((D.Tv τ).toNat : ℕ) : PassWord D.q) := by
    rw [D.tw_eq, ← Int.cast_natCast, Int.toNat_of_nonneg h0]
  rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt (hW.lt_word hle)]

/-- A sufficiently wide band word is nonzero exactly when the band index is nonzero. -/
theorem nzb_eq (hW : D.Wide) : D.nzb = decide (D.band ≠ 0) := by
  have hb : D.band < 2 ^ (2 ^ D.q) := by have := hW.fits.band_lt; omega
  unfold nzb
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, exists_modularBit_iff, ne_eq, ne_eq,
    ← ZMod.val_eq_zero, ZMod.val_natCast, Nat.mod_eq_of_lt hb]

/-- At positive degree the low slope vanishes exactly in band zero. -/
theorem sv_zero_iff (hd : 1 ≤ D.d) : D.sv 0 = 0 ↔ D.band = 0 := by
  have hpos : (0 : ℚ) < neffBandDenominator D.d := by
    unfold neffBandDenominator; push_cast; positivity
  unfold sv split RationalNeffSplit.low
  rw [ite_eq_left rfl, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact_mod_cast h
    · exact absurd h hpos.ne'
  · intro h; left; simp [h]

/-- At positive degree the high and midpoint slopes are nonzero. -/
theorem sv_ne_zero (hd : 1 ≤ D.d) {k : ℕ} (hk : 1 ≤ k) : D.sv k ≠ 0 := by
  have hpos : (0 : ℚ) < neffBandDenominator D.d := by
    unfold neffBandDenominator; push_cast; positivity
  have hb : (0 : ℚ) ≤ D.band := by positivity
  unfold sv split
  rw [ite_eq_right (by omega)]
  split_ifs
  · unfold RationalNeffSplit.high
    exact (div_pos (by linarith) hpos).ne'
  · unfold RationalNeffSplit.slope RationalNeffSplit.low RationalNeffSplit.high
    have : (0 : ℚ) < (D.band : ℚ) / neffBandDenominator D.d + ((D.band : ℚ) + 1) /
        neffBandDenominator D.d := by
      have := div_nonneg hb hpos.le
      have := div_pos (show (0 : ℚ) < D.band + 1 by linarith) hpos
      linarith
    exact (div_pos this (by norm_num)).ne'

/-- The counts are the cone degrees. -/
theorem cnt_eq (hW : D.Wide) (hdeg : D.node.value.natDegree = D.d) {τ : ℕ} (hτ : τ < 6) :
    D.cnt τ = rationalSplitConeCount D.node.value (side τ) D.x D.R (D.sv (τ / 2)) := by
  have hd := hW.d_pos
  unfold rationalSplitConeCount
  rw [← D.Tv_eq hd hτ]
  unfold cnt h
  rw [D.g_eq hW hdeg]
  by_cases hs : D.sv (τ / 2) = 0
  · rw [ite_eq_left hs]
    have hτ2 : τ < 2 := by
      by_contra hc
      exact D.sv_ne_zero hd (k := τ / 2) (by omega) hs
    have hb : D.band = 0 := (D.sv_zero_iff hd).mp (by rwa [show τ / 2 = 0 by omega] at hs)
    rw [ite_eq_left hτ2, D.nzb_eq hW, hb]
    simp
  rw [ite_eq_right hs]
  have hguard : (if τ < 2 then (decide (0 ≤ D.Tv τ) && D.nzb) else decide (0 ≤ D.Tv τ)) =
      decide (0 ≤ D.Tv τ) := by
    split_ifs with hτ2
    · have hb : D.band ≠ 0 := fun hb =>
        hs (by rw [show τ / 2 = 0 by omega]; exact (D.sv_zero_iff hd).mpr hb)
      rw [D.nzb_eq hW]
      simp [hb]
    · rfl
  rw [hguard]
  by_cases h0 : 0 ≤ D.Tv τ
  · rw [ite_eq_left (by simpa using h0), D.tw_val hW hdeg h0]
  · rw [ite_eq_right (by simpa using h0)]
    have : (D.Tv τ).toNat = 0 := by omega
    rw [this]

/-- Each guarded count is bounded by the common triangle variation bound. -/
theorem cnt_le (hW : D.Wide) (hdeg : D.node.value.natDegree = D.d) (τ : ℕ) :
    D.cnt τ ≤ 3 * (D.d + 2) := by
  unfold cnt
  split_ifs with hh
  · have h0 : 0 ≤ D.Tv τ := by
      unfold h at hh
      rw [D.g_eq hW hdeg] at hh
      split_ifs at hh <;> simp_all
    rw [D.tw_val hW hdeg h0]
    have := D.Tv_abs hdeg τ
    rw [abs_of_nonneg h0] at this
    omega
  · omega

end PassData

end RelativizedClasses
