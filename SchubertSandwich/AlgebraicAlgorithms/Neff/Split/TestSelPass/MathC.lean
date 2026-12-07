import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelPass.MathB

/-! # Tests selection, pass block: the pass bit -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial
open scoped Polynomial

namespace PassData

variable (D : PassData)

/-! ## Negated conditions -/

/-- The first range difference subtracts the positive radius bound from the center numerator. -/
theorem w1_three : D.w1 3 = (((D.m - 2 ^ (D.r + D.c) : ℤ)) : PassWord D.q) := by
  show (D.m : PassWord D.q) - ((2 ^ (D.r + D.c) : ℕ) : PassWord D.q) = _
  push_cast
  ring

/-- The other range difference subtracts the center numerator from the negative radius bound. -/
theorem w1_four (hW : D.Wide) : D.w1 4 = (((-2 ^ (D.r + D.c) - D.m : ℤ)) : PassWord D.q) := by
  show ((2 ^ (2 ^ D.q) - 2 ^ (D.r + D.c) : ℕ) : PassWord D.q) - (D.m : PassWord D.q) = _
  have hle : 2 ^ (D.r + D.c) ≤ 2 ^ (2 ^ D.q) :=
    Nat.pow_le_pow_right (by norm_num) (by have := hW.fits.rc_lt; omega)
  rw [Nat.cast_sub hle, ZMod.natCast_self]
  push_cast
  ring

/-- Both signed range differences fit within the combined parameter bound. -/
theorem m_bound (hm : |D.m| ≤ 2 ^ (D.r + D.c + 4)) :
    |D.m - 2 ^ (D.r + D.c)| ≤ 2 ^ (D.r + D.c + 4 * D.d + 9) ∧
      |-2 ^ (D.r + D.c) - D.m| ≤ 2 ^ (D.r + D.c + 4 * D.d + 9) := by
  have h1 : (2 : ℤ) ^ (D.r + D.c + 4) = 2 ^ (D.r + D.c) * 16 := by rw [pow_add]; norm_num
  have h2 : (2 : ℤ) ^ (D.r + D.c + 4 * D.d + 9) = 2 ^ (D.r + D.c) * 2 ^ (4 * D.d + 9) := by
    rw [← pow_add]; ring_nf
  have h3 : (32 : ℤ) ≤ 2 ^ (4 * D.d + 9) := by
    calc (32 : ℤ) = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ (4 * D.d + 9) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h4 : (0 : ℤ) < 2 ^ (D.r + D.c) := by positivity
  have h5 : (2 : ℤ) ^ (D.r + D.c) * 32 ≤ 2 ^ (D.r + D.c + 4 * D.d + 9) := by
    rw [h2]; exact mul_le_mul_of_nonneg_left h3 h4.le
  rw [abs_le] at hm ⊢
  rw [abs_le]
  constructor <;> constructor <;> linarith [hm.1, hm.2]

/-- Each cone count fits within the combined parameter bound for word comparisons. -/
theorem cnt_word (hW : D.Wide) (hdeg : D.node.value.natDegree = D.d) (τ : ℕ) :
    D.cnt τ ≤ 2 ^ (D.r + D.c + 4 * D.d + 9) :=
  (D.cnt_le hW hdeg τ).trans D.three_le_pow

/-- The nonzero flag detects unequal cone counts at the first two slopes. -/
theorem nz_eq (hW : D.Wide) (hdeg : D.node.value.natDegree = D.d) {s : ℕ} (hs : s < 2) :
    D.nz s = decide (D.cnt s ≠ D.cnt (2 + s)) := by
  unfold nz cw
  rw [ite_eq_left hs, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, exists_modularBit_iff,
    ne_eq, ne_eq, sub_eq_zero, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt (hW.lt_word (D.cnt_word hW hdeg s)),
    Nat.mod_eq_of_lt (hW.lt_word (D.cnt_word hW hdeg (2 + s)))]

/-- The sign of the threshold difference detects an excessive cone count. -/
theorem cmp_sign (hW : D.Wide) (hdeg : D.node.value.natDegree = D.d) {s : ℕ} (hs : s < 2) :
    passWB (D.cw (2 + s)) (2 ^ D.q - 1) = decide (passK D.d < D.cnt (2 + s)) := by
  have e : D.cw (2 + s) = ((((passK D.d : ℕ) : ℤ) - (D.cnt (2 + s) : ℕ) : ℤ) : PassWord D.q) := by
    unfold cw
    rw [ite_eq_right (by omega), show (2 + s) % 2 = s by omega]
    push_cast
    ring
  have hK : passK D.d ≤ 2 ^ (D.r + D.c + 4 * D.d + 9) := by
    have := D.three_le_pow
    unfold passK
    omega
  have hc := D.cnt_word hW hdeg (2 + s)
  have hK' : ((passK D.d : ℕ) : ℤ) ≤ 2 ^ (D.r + D.c + 4 * D.d + 9) := by exact_mod_cast hK
  have hc' : ((D.cnt (2 + s) : ℕ) : ℤ) ≤ 2 ^ (D.r + D.c + 4 * D.d + 9) := by exact_mod_cast hc
  rw [e, sign_bit hW]
  · rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    omega
  · rw [abs_le]
    constructor <;> omega

/-- The negated conditions, by their meaning. -/
noncomputable def yspec (i : ℕ) : Bool :=
  if i = 0 then !decide (D.m - 2 ^ (D.r + D.c) < 0)
  else if i = 1 then !decide (-2 ^ (D.r + D.c) - D.m < 0)
  else if i ≤ 10 then !D.avoidVal (i - 2)
  else if i ≤ 12 then decide (D.cnt (i - 11) ≠ D.cnt (2 + (i - 11)))
  else if i ≤ 14 then decide (passK D.d < D.cnt (2 + (i - 13)))
  else false

/-- With fitting words, each Boolean failure flag equals its mathematical test. -/
theorem y_eq (hW : D.Wide) (hdeg : D.node.value.natDegree = D.d)
    (hm : |D.m| ≤ 2 ^ (D.r + D.c + 4)) (i : ℕ) : D.y i = D.yspec i := by
  unfold y yspec
  split_ifs with h0 h1 h2 h3 h4
  · rw [D.w1_three, sign_bit hW (D.m_bound hm).1]
  · rw [D.w1_four hW, sign_bit hW (D.m_bound hm).2]
  · rfl
  · exact D.nz_eq hW hdeg (by omega)
  · exact D.cmp_sign hW hdeg (by omega)
  · rfl

/-- The negated disjunction holds exactly when all sixteen failure flags are clear. -/
theorem orv_iff : (!D.orv) = true ↔ ∀ i < 16, D.y i = false := by
  unfold orv
  rw [Bool.not_eq_true', decide_eq_false_iff_not, not_exists]
  constructor
  · intro h i hi
    simpa using h ⟨i, hi⟩
  · intro h j
    simp [h j.val j.isLt]

/-- The pass conditions. -/
def Conj : Prop :=
  (D.m - 2 ^ (D.r + D.c) < 0 ∧ -2 ^ (D.r + D.c) - D.m < 0) ∧
    (D.avoidVal 0 = true ∧ D.avoidVal 1 = true ∧ D.avoidVal 2 = true ∧ D.avoidVal 3 = true ∧
      D.avoidVal 4 = true ∧ D.avoidVal 5 = true ∧ D.avoidVal 6 = true ∧ D.avoidVal 7 = true ∧
      D.avoidVal 8 = true) ∧
    (D.cnt 0 = D.cnt 2 ∧ D.cnt 1 = D.cnt 3 ∧ D.cnt 2 ≤ passK D.d ∧ D.cnt 3 ≤ passK D.d)

/-- Clearing every mathematical failure flag is equivalent to the pass conditions. -/
theorem yspec_iff : (∀ i < 16, D.yspec i = false) ↔ D.Conj := by
  unfold Conj
  constructor
  · intro h
    have h0 := h 0 (by norm_num); have h1 := h 1 (by norm_num)
    have h2 := h 2 (by norm_num); have h3 := h 3 (by norm_num)
    have h4 := h 4 (by norm_num); have h5 := h 5 (by norm_num)
    have h6 := h 6 (by norm_num); have h7 := h 7 (by norm_num)
    have h8 := h 8 (by norm_num); have h9 := h 9 (by norm_num)
    have h10 := h 10 (by norm_num); have h11 := h 11 (by norm_num)
    have h12 := h 12 (by norm_num); have h13 := h 13 (by norm_num)
    have h14 := h 14 (by norm_num)
    simp only [yspec] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    simp at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    exact ⟨⟨by omega, by omega⟩, ⟨h2, h3, h4, h5, h6, h7, h8, h9, h10⟩,
      ⟨h11, h12, by omega, by omega⟩⟩
  · rintro ⟨⟨a, b⟩, ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8⟩, ⟨c0, c1, k0, k1⟩⟩ i hi
    interval_cases i <;> simp [yspec, a, b, v0, v1, v2, v3, v4, v5, v6, v7, v8, c0, c1] <;> omega

/-- The circuit pass bit is true exactly when the pass conditions hold. -/
theorem pass_bit_iff (hW : D.Wide) (hdeg : D.node.value.natDegree = D.d)
    (hm : |D.m| ≤ 2 ^ (D.r + D.c + 4)) : (!D.orv) = true ↔ D.Conj := by
  rw [orv_iff, ← yspec_iff]
  constructor
  · intro h i hi; rw [← D.y_eq hW hdeg hm]; exact h i hi
  · intro h i hi; rw [D.y_eq hW hdeg hm]; exact h i hi

/-! ## The rational pass test -/

/-- The strict absolute center bound is equivalent to both signed numerator tests. -/
theorem abs_iff : |D.x| < 2 ^ D.r ↔ (D.m - 2 ^ (D.r + D.c) < 0 ∧ -2 ^ (D.r + D.c) - D.m < 0) := by
  have hc : (0 : ℚ) < 2 ^ D.c := by positivity
  unfold x
  rw [abs_div, abs_of_pos hc, div_lt_iff₀ hc, ← pow_add, abs_lt]
  constructor
  · rintro ⟨h1, h2⟩
    constructor
    · have : (D.m : ℚ) < (2 : ℚ) ^ (D.r + D.c) := h2
      exact_mod_cast (by linarith : (D.m : ℚ) - 2 ^ (D.r + D.c) < 0)
    · exact_mod_cast (by linarith : -(2 : ℚ) ^ (D.r + D.c) - D.m < 0)
  · rintro ⟨h1, h2⟩
    have h1' : ((D.m - 2 ^ (D.r + D.c) : ℤ) : ℚ) < 0 := by exact_mod_cast h1
    have h2' : ((-2 ^ (D.r + D.c) - D.m : ℤ) : ℚ) < 0 := by exact_mod_cast h2
    push_cast at h1' h2'
    constructor <;> linarith

/-- The first point represents the real dyadic center. -/
theorem point_val0 : (D.point 0).value = ⟨D.x, 0⟩ := D.center_value

/-- The segment avoidance test agrees with the avoidance result for the addressed contour ray. -/
theorem avoid_ray (hd : 1 ≤ D.d) {P : ℚ[X]}
    (hval : D.node.value = P.map (algebraMap ℚ GaussianRational)) (right upper : Bool) {k : ℕ}
    (hk : k < 2) :
    rationalLineAvoidsRoots (P.map (algebraMap ℚ GaussianRational)) ⟨D.x, 0⟩
        (rationalSplitVertex right upper D.x D.R (D.sv k)) =
      D.avoidVal (1 + 4 * k + 2 * right.toNat + upper.toNat) := by
  have o_lt : 2 * right.toNat + upper.toNat < 4 := by cases right <;> cases upper <;> decide
  unfold avoidVal passAvoidA passAvoidB
  rw [ite_eq_right (by omega), point_val0, ← hval]
  congr 1
  have hp : (if 1 + 4 * k + 2 * right.toNat + upper.toNat = 0 then 2
      else if 1 + 4 * k + 2 * right.toNat + upper.toNat ≤ 4 then
        3 + 3 * (1 + 4 * k + 2 * right.toNat + upper.toNat - 1)
      else 4 + 3 * (1 + 4 * k + 2 * right.toNat + upper.toNat - 5)) =
      (3 * (2 * right.toNat + upper.toNat) + k) + 3 := by
    split_ifs <;> omega
  rw [hp, point_vertex, show (3 * (2 * right.toNat + upper.toNat) + k) / 3 =
      2 * right.toNat + upper.toNat by omega,
    show (3 * (2 * right.toNat + upper.toNat) + k) % 3 = k by omega, D.vertex_value hd (by omega)]
  cases right <;> cases upper <;> rfl

/-- The first avoidance test checks the real segment between the two clearance offsets. -/
theorem avoid_center {P : ℚ[X]} (hval : D.node.value = P.map (algebraMap ℚ GaussianRational)) :
    rationalLineAvoidsRoots (P.map (algebraMap ℚ GaussianRational))
        ⟨D.x - (1 / 2 : ℚ) ^ D.c, 0⟩ ⟨D.x + (1 / 2 : ℚ) ^ D.c, 0⟩ = D.avoidVal 0 := by
  unfold avoidVal
  rw [← hval]
  show _ = rationalLineAvoidsRoots D.node.value (D.point 1).value (D.point 2).value
  rw [point_one, point_two, shift_neg_value, shift_pos_value]

/-- For a valid triangle address, the guarded count equals the rational split cone count. -/
theorem cone_eq (hW : D.Wide) (hdeg : D.node.value.natDegree = D.d) {P : ℚ[X]}
    (hval : D.node.value = P.map (algebraMap ℚ GaussianRational)) {τ : ℕ} (hτ : τ < 6) :
    rationalSplitConeCount (P.map (algebraMap ℚ GaussianRational)) (side τ) D.x D.R
      (D.sv (τ / 2)) = D.cnt τ := by
  rw [D.cnt_eq hW hdeg hτ, hval]

/-- The balance inequality is equivalent to comparison with the integer threshold. -/
theorem passK_iff (n : ℕ) (d : ℕ) : 24 * n ≤ 23 * d ↔ n ≤ passK d := by
  unfold passK
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  omega

/-- The Boolean pass value agrees with Neff's mathematical split test. -/
theorem rational_pass (hW : D.Wide) (hdeg : D.node.value.natDegree = D.d)
    (hm : |D.m| ≤ 2 ^ (D.r + D.c + 4)) {P : ℚ[X]} (hP : P.natDegree = D.d)
    (hval : D.node.value = P.map (algebraMap ℚ GaussianRational)) :
    (!D.orv) = rationalNeffSplitPass P (2 ^ D.r) ((1 / 2 : ℚ) ^ D.c) D.R D.split := by
  have hd := hW.d_pos
  have hmap : (P.map (algebraMap ℚ GaussianRational)).natDegree = D.d := by
    rw [← hval]; exact hdeg
  rw [Bool.eq_iff_iff, D.pass_bit_iff hW hdeg hm]
  unfold rationalNeffSplitPass rationalCenterClear rationalSplitBandPass rationalSplitRaysClear
  rw [hP, hmap, show D.split.center = D.x from rfl, show D.split.low D.d = D.sv 0 from rfl,
    show D.split.high D.d = D.sv 1 from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]
  have a1 : rationalLineAvoidsRoots (P.map (algebraMap ℚ GaussianRational)) ⟨D.x, 0⟩
      (rationalSplitVertex false false D.x D.R (D.sv 0)) = D.avoidVal 1 :=
    D.avoid_ray hd hval false false (k := 0) (by norm_num)
  have a2 : rationalLineAvoidsRoots (P.map (algebraMap ℚ GaussianRational)) ⟨D.x, 0⟩
      (rationalSplitVertex false true D.x D.R (D.sv 0)) = D.avoidVal 2 :=
    D.avoid_ray hd hval false true (k := 0) (by norm_num)
  have a3 : rationalLineAvoidsRoots (P.map (algebraMap ℚ GaussianRational)) ⟨D.x, 0⟩
      (rationalSplitVertex true false D.x D.R (D.sv 0)) = D.avoidVal 3 :=
    D.avoid_ray hd hval true false (k := 0) (by norm_num)
  have a4 : rationalLineAvoidsRoots (P.map (algebraMap ℚ GaussianRational)) ⟨D.x, 0⟩
      (rationalSplitVertex true true D.x D.R (D.sv 0)) = D.avoidVal 4 :=
    D.avoid_ray hd hval true true (k := 0) (by norm_num)
  have a5 : rationalLineAvoidsRoots (P.map (algebraMap ℚ GaussianRational)) ⟨D.x, 0⟩
      (rationalSplitVertex false false D.x D.R (D.sv 1)) = D.avoidVal 5 :=
    D.avoid_ray hd hval false false (k := 1) (by norm_num)
  have a6 : rationalLineAvoidsRoots (P.map (algebraMap ℚ GaussianRational)) ⟨D.x, 0⟩
      (rationalSplitVertex false true D.x D.R (D.sv 1)) = D.avoidVal 6 :=
    D.avoid_ray hd hval false true (k := 1) (by norm_num)
  have a7 : rationalLineAvoidsRoots (P.map (algebraMap ℚ GaussianRational)) ⟨D.x, 0⟩
      (rationalSplitVertex true false D.x D.R (D.sv 1)) = D.avoidVal 7 :=
    D.avoid_ray hd hval true false (k := 1) (by norm_num)
  have a8 : rationalLineAvoidsRoots (P.map (algebraMap ℚ GaussianRational)) ⟨D.x, 0⟩
      (rationalSplitVertex true true D.x D.R (D.sv 1)) = D.avoidVal 8 :=
    D.avoid_ray hd hval true true (k := 1) (by norm_num)
  have c0 : rationalSplitConeCount (P.map (algebraMap ℚ GaussianRational)) false D.x D.R
    (D.sv 0) = D.cnt 0 :=
    D.cone_eq hW hdeg hval (τ := 0) (by norm_num)
  have c1 : rationalSplitConeCount (P.map (algebraMap ℚ GaussianRational)) true D.x D.R (D.sv 0)
    = D.cnt 1 :=
    D.cone_eq hW hdeg hval (τ := 1) (by norm_num)
  have c2 : rationalSplitConeCount (P.map (algebraMap ℚ GaussianRational)) false D.x D.R
    (D.sv 1) = D.cnt 2 :=
    D.cone_eq hW hdeg hval (τ := 2) (by norm_num)
  have c3 : rationalSplitConeCount (P.map (algebraMap ℚ GaussianRational)) true D.x D.R (D.sv 1)
    = D.cnt 3 :=
    D.cone_eq hW hdeg hval (τ := 3) (by norm_num)
  rw [D.avoid_center hval, a1, a2, a3, a4, a5, a6, a7, a8, c0, c1, c2, c3, passK_iff, passK_iff,
    abs_iff]
  unfold Conj
  constructor
  · rintro ⟨ab, ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8⟩, ⟨e0, e1, k0, k1⟩⟩
    exact ⟨ab, v0, ⟨⟨v1, v2⟩, v3, v4⟩, ⟨⟨v5, v6⟩, v7, v8⟩, ⟨e0, k0⟩, e1, k1⟩
  · rintro ⟨ab, v0, ⟨⟨v1, v2⟩, v3, v4⟩, ⟨⟨v5, v6⟩, v7, v8⟩, ⟨e0, k0⟩, e1, k1⟩
    exact ⟨ab, ⟨v0, v1, v2, v3, v4, v5, v6, v7, v8⟩, ⟨e0, e1, k0, k1⟩⟩

end PassData

end RelativizedClasses
