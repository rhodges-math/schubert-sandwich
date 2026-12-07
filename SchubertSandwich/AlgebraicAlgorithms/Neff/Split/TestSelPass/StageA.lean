import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelPass.Step

/-! # Tests selection, pass block: input, first subtractions, radius and vertices -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- A bit of the three-fraction operand record belongs to the addressed fraction block. -/
theorem operands_bit {q : ℕ} (a b c : GaussianFraction) {j : ℕ} (hj : j < 3 * (3 * 2 ^ q)) :
    gaussianFractionRecordsBits (q := q) (splitVertexOperands a b c) ⟨j, hj⟩ =
      if j < 3 * 2 ^ q then passRB q a j
      else if j < 2 * (3 * 2 ^ q) then passRB q b (j - 3 * 2 ^ q)
      else passRB q c (j - 2 * (3 * 2 ^ q)) := by
  have hM : 0 < 3 * 2 ^ q := by positivity
  unfold gaussianFractionRecordsBits LayerSchedule.packBlocks
  rw [dite_eq_left (Nat.mod_lt _ hM)]
  split_ifs with h1 h2
  · have e1 : j / (3 * 2 ^ q) = 0 := Nat.div_eq_of_lt h1
    have e2 : j % (3 * 2 ^ q) = j := Nat.mod_eq_of_lt h1
    rw [passRB_record a h1]
    simp [e1, e2, splitVertexOperands]
  · have e1 : j / (3 * 2 ^ q) = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have e2 : j % (3 * 2 ^ q) = j - 3 * 2 ^ q := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [passRB_record b (by omega)]
    simp [e1, e2, splitVertexOperands]
  · have e1 : j / (3 * 2 ^ q) = 2 := Nat.div_eq_of_lt_le (by omega) (by omega)
    have e2 : j % (3 * 2 ^ q) = j - 2 * (3 * 2 ^ q) := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega)]
      omega
    rw [passRB_record c (by omega)]
    simp [e1, e2, splitVertexOperands]

namespace PassData

variable (D : PassData)

/-- The input registers agree with the ideal file through the polynomial, center, and band
fields. -/
theorem holds_S0 : D.Holds (passS0 D.q) (passB1 D.q) := by
  intro i hi
  exact bitSource_contents (fun j => D.ideal j.val) ⟨i, hi⟩

/-- Operands of the first subtraction bank. -/
def subX (b : ℕ) : PassWord D.q :=
  if b = 2 then ((D.band : ℕ) : PassWord D.q)
  else if b = 4 then ((2 ^ (2 ^ D.q) - 2 ^ (D.r + D.c) : ℕ) : PassWord D.q)
  else (D.m : PassWord D.q)

/-- The second word in a selected center or band subtraction. -/
def subY (b : ℕ) : PassWord D.q :=
  if b = 0 then 1 else if b = 1 ∨ b = 2 then -1
  else if b = 3 then ((2 ^ (D.r + D.c) : ℕ) : PassWord D.q) else (D.m : PassWord D.q)

/-- Subtracting the two routed words gives the prescribed shift or range difference. -/
theorem sub1_eq {b : ℕ} (hb : b < 5) : D.subX b - D.subY b = D.w1 b := by
  rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4) with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- After the first subtraction bank, the ideal file also includes the five difference words. -/
theorem holds_S1 (hF : D.WordFits) : D.Holds (passS1 D.q D.r D.c) (passB2 D.q) := by
  unfold passS1
  refine D.holds_regStage D.holds_S0 le_rfl (by pomega) ?_
  intro read hr x hx
  have hx' : x < 5 * 2 ^ D.q := by pomega
  have hg : ∀ b < 5, ∀ j < 2 * 2 ^ D.q, (passSub1Gate D.q D.r D.c b j).eval read =
      if j < 2 ^ D.q then passWB (D.subX b) j else passWB (D.subY b) (j - 2 ^ D.q) := by
    intro b hb j hj
    unfold passSub1Gate
    by_cases h1 : j < 2 ^ D.q
    · rw [ite_eq_left h1, ite_eq_left h1]
      rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4) with rfl | rfl | rfl | rfl | rfl
      · show read _ = passWB (D.m : PassWord D.q) j
        exact (hr _ (by pomega)).trans (D.ideal_m h1)
      · show read _ = passWB (D.m : PassWord D.q) j
        exact (hr _ (by pomega)).trans (D.ideal_m h1)
      · show read _ = passWB ((D.band : ℕ) : PassWord D.q) j
        exact (hr _ (by pomega)).trans (D.ideal_band h1)
      · show read _ = passWB (D.m : PassWord D.q) j
        exact (hr _ (by pomega)).trans (D.ideal_m h1)
      · show decide (D.r + D.c ≤ j) =
          passWB ((2 ^ (2 ^ D.q) - 2 ^ (D.r + D.c) : ℕ) : PassWord D.q) j
        rw [passWB_mask (by have := hF.rc_lt; omega) h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      have h1' : j - 2 ^ D.q < 2 ^ D.q := by omega
      rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4) with rfl | rfl | rfl | rfl | rfl
      · show decide (j - 2 ^ D.q = 0) = passWB (1 : PassWord D.q) (j - 2 ^ D.q)
        rw [passWB_one]
      · show true = passWB (-1 : PassWord D.q) (j - 2 ^ D.q)
        rw [passWB_neg_one h1']
      · show true = passWB (-1 : PassWord D.q) (j - 2 ^ D.q)
        rw [passWB_neg_one h1']
      · show decide (j - 2 ^ D.q = D.r + D.c) =
          passWB ((2 ^ (D.r + D.c) : ℕ) : PassWord D.q) (j - 2 ^ D.q)
        rw [passWB_two_pow hF.rc_lt]
      · show read _ = passWB (D.m : PassWord D.q) (j - 2 ^ D.q)
        exact (hr _ (by pomega)).trans (D.ideal_m h1')
  obtain ⟨h1, h2⟩ := subBank_read (n := 5) (passSub1Gate D.q D.r D.c) read D.subX D.subY hg hx'
  refine ⟨h1, h2.trans ?_⟩
  have hb : x / 2 ^ D.q < 5 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr hx'
  rw [D.ideal_seg1 hx', D.sub1_eq hb]
  rfl

/-- Appending the radius fraction preserves agreement with the ideal file through that record. -/
theorem holds_S2 (hF : D.WordFits) : D.Holds (passS2 D.q D.d D.r D.c) (passB3 D.q) := by
  unfold passS2
  refine D.holds_regStage (D.holds_S1 hF) (regStage_width_ge _ _ _ _ _ _) (by pomega) ?_
  intro read _ x hx
  have hx' : x < 3 * 2 ^ D.q := by pomega
  refine ⟨lt_of_lt_of_le hx' (passRad D.q D.d D.r D.c).resultCount_le, ?_⟩
  refine (LayerSchedule.eval_eq_contents (passRad D.q D.d D.r D.c) _ ⟨x, hx'⟩).symm.trans ?_
  refine (fractionGeometricRadiusSchedule_eval hF.q3 hF.samples_le (passDen_pos D.d) _
    ⟨x, hx'⟩).trans ?_
  rw [D.ideal_rad hx', passRB_record _ hx']
  rfl

/-- The vertex schedule has space for the retained data and all computed orientations. -/
theorem passSV_width (o : ℕ) :
    passB3 D.q + o * (3 * (3 * 2 ^ D.q)) ≤ (passSV D.q D.d D.r D.c o).width := by
  cases o with
  | zero =>
    rw [zero_mul, add_zero]
    exact regStage_width_ge _ _ _ _ _ _
  | succ o => exact regStage_width_ge _ _ _ _ _ _

/-- The vertex route supplies the addressed bit of its center, radius, or slope operand. -/
theorem vertexGate_bit (hF : D.WordFits) {read : ℕ → Bool} (hr : D.Reads read (passB3 D.q))
    {k j : ℕ} (hj : j < 3 * (3 * 2 ^ D.q)) :
    (passVertexGate D.q D.d D.c k j).eval read =
      gaussianFractionRecordsBits (q := D.q)
        (splitVertexOperands (centerFraction D.c D.m) D.radius (D.slope k)) ⟨j, hj⟩ := by
  rw [operands_bit]
  unfold passVertexGate
  by_cases h1 : j < 3 * 2 ^ D.q
  · rw [ite_eq_left h1, ite_eq_left h1]
    exact D.center_bit (hr.mono (by pomega)) h1 hF
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : j < 2 * (3 * 2 ^ D.q)
  · rw [ite_eq_left h2, ite_eq_left h2]
    show read _ = _
    rw [hr _ (by pomega), D.ideal_rad (by omega)]
  · rw [ite_eq_right h2, ite_eq_right h2]
    exact D.slope_bit (hr.mono (by pomega)) (by omega) hF

/-- The ideal file is correct through the vertices of every computed orientation. -/
theorem holds_SV (hF : D.WordFits) :
    ∀ o, o ≤ 4 → D.Holds (passSV D.q D.d D.r D.c o) (passB3 D.q + o * (3 * (3 * 2 ^ D.q)))
  | 0, _ => by
    show D.Holds (passS2 D.q D.d D.r D.c) (passB3 D.q + 0 * (3 * (3 * 2 ^ D.q)))
    rw [zero_mul, add_zero]
    exact D.holds_S2 hF
  | o + 1, ho => by
    have ih := holds_SV hF o (by omega)
    show D.Holds (regStage (passSV D.q D.d D.r D.c o) (passB3 D.q + o * (3 * (3 * 2 ^ D.q)))
      ((passVert D.q o).replicate 3) (bankRoute (passVert D.q o) (passVertexGate D.q D.d D.c))
      (passB3 D.q + (o + 1) * (3 * (3 * 2 ^ D.q)))
      (bankGather (passVert D.q o).width (3 * 2 ^ D.q))) _
    have hK : o * (3 * (3 * 2 ^ D.q)) ≤ (o + 1) * (3 * (3 * 2 ^ D.q)) :=
      Nat.mul_le_mul_right _ (by omega)
    refine D.holds_regStage ih (D.passSV_width o) (by omega) ?_
    intro read hr x hx
    rw [Nat.succ_mul] at hx
    have hx' : x < 3 * (3 * 2 ^ D.q) := by omega
    have hM : 0 < 3 * 2 ^ D.q := by positivity
    obtain ⟨h1, h2⟩ := bank_read (passVert D.q o) 3 (3 * 2 ^ D.q) (passVertexGate D.q D.d D.c) read
      (fun k => gaussianFractionRecordsBits (q := D.q)
        (splitVertexOperands (centerFraction D.c D.m) D.radius (D.slope k)))
      (fun k _ j => D.vertexGate_bit hF (hr.mono (by pomega)) j.isLt)
      (passVert D.q o).resultCount_le hx'
    refine ⟨h1, h2.trans ?_⟩
    have hk : x % (3 * 2 ^ D.q) < 3 * 2 ^ D.q := Nat.mod_lt _ hM
    refine (LayerSchedule.eval_eq_contents (passVert D.q o) _ ⟨_, hk⟩).symm.trans ?_
    refine (fractionSplitVertexSchedule_eval hF.q3 _ _ _ _ _ _).trans ?_
    have hlt : o * (3 * (3 * 2 ^ D.q)) + x < 12 * (3 * 2 ^ D.q) := by
      have : (o + 1) * (3 * (3 * 2 ^ D.q)) ≤ 4 * (3 * (3 * 2 ^ D.q)) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.succ_mul] at this
      omega
    rw [Nat.add_assoc, D.ideal_segV hlt]
    unfold segV
    have e : o * (3 * (3 * 2 ^ D.q)) + x =
        (3 * o + x / (3 * 2 ^ D.q)) * (3 * 2 ^ D.q) + x % (3 * 2 ^ D.q) := by
      conv_lhs => rw [← Nat.div_add_mod x (3 * 2 ^ D.q)]
      ring
    have ht : x / (3 * 2 ^ D.q) < 3 := (Nat.div_lt_iff_lt_mul hM).mpr (by omega)
    have e3 : (3 * o + x / (3 * 2 ^ D.q)) / 3 = o := by
      generalize x / (3 * 2 ^ D.q) = t at ht ⊢
      omega
    have e4 : (3 * o + x / (3 * 2 ^ D.q)) % 3 = x / (3 * 2 ^ D.q) := by
      generalize x / (3 * 2 ^ D.q) = t at ht ⊢
      omega
    rw [e, pdiv hk, pmod hk, e3, e4, passRB_record _ hk]
    rfl

/-- After all four orientations the full bank of vertex records agrees with the ideal file. -/
theorem holds_S6 (hF : D.WordFits) : D.Holds (passSV D.q D.d D.r D.c 4) (passB4 D.q) := by
  have h := D.holds_SV hF 4 le_rfl
  rwa [show passB3 D.q + 4 * (3 * (3 * 2 ^ D.q)) = passB4 D.q by pomega] at h

end PassData

end RelativizedClasses
