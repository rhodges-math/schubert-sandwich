import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelPass.StageB

/-! # Tests selection, pass block: counts, comparisons, the pass bit and the output -/

namespace RelativizedClasses

open Complexity PolynomialSystems

namespace PassData

variable (D : PassData)

/-- An addressed triangle and bit read the modular encoding of its guarded count. -/
theorem segCnt_at {k b : ℕ} (hb : b < 2 ^ D.q) :
    D.segCnt (k * 2 ^ D.q + b) = passWB ((D.cnt k : ℕ) : PassWord D.q) b := by
  unfold segCnt; rw [pdiv hb, pmod hb]

/-- An addressed comparison and bit read its modular difference word. -/
theorem segCmp_at {k b : ℕ} (hb : b < 2 ^ D.q) : D.segCmp (k * 2 ^ D.q + b) = passWB
    (D.cw k) b := by
  unfold segCmp; rw [pdiv hb, pmod hb]

/-- A valid word index and a bit within that word give a valid packed address. -/
theorem mul_add_lt {k b n : ℕ} (hk : k < n) (hb : b < 2 ^ D.q) : k * 2 ^ D.q + b < n * 2 ^ D.q := by
  have : (k + 1) * 2 ^ D.q ≤ n * 2 ^ D.q := Nat.mul_le_mul_right _ hk
  rw [Nat.succ_mul] at this
  omega

section Stages

variable {avoid variation : ℕ → ℕ → LayerSchedule}

/-- The count guards, comparisons and failure tests give the ideal register prefix through all
flags. -/
theorem holds_S18 (h12 : D.Holds (passS12 avoid variation D.q D.d D.r D.c) (passB10 D.q))
    (hF : D.WordFits) :
    D.Holds (passS18 avoid variation D.q D.d D.r D.c) (passB16 D.q) := by
  have hN : 0 < 2 ^ D.q := Nat.two_pow_pos _
  -- g
  have h13 : D.Holds (passS13 avoid variation D.q D.d D.r D.c) (passB11 D.q) := by
    unfold passS13
    refine D.holds_regStage h12 (by unfold passS12; exact regStage_width_ge _ _ _ _ _ _)
      (by pomega) ?_
    intro read hr x hx
    have hx' : x < 6 := by pomega
    refine ⟨hx', ?_⟩
    refine (bitSource_contents _ ⟨x, hx'⟩).trans ?_
    show (!(read _)) = _
    have := D.mul_add_lt (b := 2 ^ D.q - 1) hx' (by omega)
    rw [hr _ (by pomega), Nat.add_assoc, D.ideal_segT (D.mul_add_lt hx' (by omega)),
      D.segT_at (by omega), D.ideal_g hx']
    rfl
  -- h
  have h14 : D.Holds (passS14 avoid variation D.q D.d D.r D.c) (passB12 D.q) := by
    unfold passS14
    refine D.holds_regStage h13 (regStage_width_ge _ _ _ _ _ _) (by pomega) ?_
    intro read hr x hx
    have hx' : x < 6 := by pomega
    refine ⟨hx', ?_⟩
    refine (bitSource_contents _ ⟨x, hx'⟩).trans ?_
    rw [D.ideal_h hx']
    show (passHGate D.q x).eval read = _
    unfold passHGate h
    by_cases h2 : x < 2
    · rw [ite_eq_left h2, ite_eq_left h2]
      show (read _ && read _) = _
      rw [hr _ (by pomega), hr _ (by pomega), D.ideal_g hx', D.ideal_nzb]
    · rw [ite_eq_right h2, ite_eq_right h2]
      show read _ = _
      rw [hr _ (by pomega), D.ideal_g hx']
  -- counts
  have h15 : D.Holds (passS15 avoid variation D.q D.d D.r D.c) (passB13 D.q) := by
    unfold passS15
    refine D.holds_regStage h14 (regStage_width_ge _ _ _ _ _ _) (by pomega) ?_
    intro read hr x hx
    have hx' : x < 6 * 2 ^ D.q := by pomega
    refine ⟨hx', ?_⟩
    refine (bitSource_contents _ ⟨x, hx'⟩).trans ?_
    have hτ : x / 2 ^ D.q < 6 := (Nat.div_lt_iff_lt_mul hN).mpr hx'
    have hb : x % 2 ^ D.q < 2 ^ D.q := Nat.mod_lt _ hN
    rw [D.ideal_segCnt hx']
    show (passCountGate D.q x).eval read = _
    unfold segCnt cnt passCountGate
    by_cases hh : D.h (x / 2 ^ D.q) = true
    · rw [ite_eq_left hh, passWB_half]
      by_cases h2 : x % 2 ^ D.q + 1 < 2 ^ D.q
      · rw [ite_eq_left h2]
        show (read _ && read _) = _
        have := D.mul_add_lt hτ h2
        rw [hr _ (by pomega), hr _ (by pomega), D.ideal_h hτ, hh, Nat.add_assoc,
          D.ideal_segT (D.mul_add_lt hτ h2), D.segT_at h2, Bool.true_and]
      · rw [ite_eq_right h2, show x % 2 ^ D.q + 1 = 2 ^ D.q by omega, passWB_top]
        rfl
    · rw [ite_eq_right hh, Nat.cast_zero, passWB_zero]
      split_ifs with h2
      · show (read _ && read _) = _
        rw [hr _ (by pomega), D.ideal_h hτ]
        simp [hh]
      · rfl
  -- comparisons
  have h16 : D.Holds (passS16 avoid variation D.q D.d D.r D.c) (passB14 D.q) := by
    unfold passS16
    refine D.holds_regStage h15 (regStage_width_ge _ _ _ _ _ _) (by pomega) ?_
    intro read hr x hx
    have hx' : x < 4 * 2 ^ D.q := by pomega
    have hg : ∀ s < 4, ∀ j < 2 * 2 ^ D.q, (passCmpGate D.q D.d s j).eval read =
        if j < 2 ^ D.q then
          passWB (if s < 2 then ((D.cnt s : ℕ) : PassWord D.q) else ((passK D.d : ℕ)
            : PassWord D.q)) j
        else passWB ((D.cnt (2 + s % 2) : ℕ) : PassWord D.q) (j - 2 ^ D.q) := by
      intro s hs j hj
      unfold passCmpGate
      by_cases h1 : j < 2 ^ D.q
      · rw [ite_eq_left h1, ite_eq_left h1]
        by_cases h2 : s < 2
        · rw [ite_eq_left h2, ite_eq_left h2]
          show read _ = _
          have := D.mul_add_lt (n := 6) (k := s) (by omega) h1
          rw [hr _ (by pomega), Nat.add_assoc, D.ideal_segCnt (D.mul_add_lt (by omega) h1),
            D.segCnt_at h1]
        · rw [ite_eq_right h2, ite_eq_right h2, passWB_natCast hF.k_lt]
          rfl
      · rw [ite_eq_right h1, ite_eq_right h1]
        show read _ = _
        have h1' : j - 2 ^ D.q < 2 ^ D.q := by omega
        have h3 : 2 + s % 2 < 6 := by omega
        rw [hr _ (by have := D.mul_add_lt h3 h1'; pomega), Nat.add_assoc,
          D.ideal_segCnt (D.mul_add_lt h3 h1'), D.segCnt_at h1']
    obtain ⟨h1, h2⟩ := subBank_read (n := 4) (passCmpGate D.q D.d) read _ _ hg hx'
    refine ⟨h1, h2.trans ?_⟩
    rw [D.ideal_segCmp hx']
    unfold segCmp cw
    have hs : x / 2 ^ D.q < 4 := (Nat.div_lt_iff_lt_mul hN).mpr hx'
    by_cases h2 : x / 2 ^ D.q < 2
    · rw [ite_eq_left h2, ite_eq_left h2, Nat.mod_eq_of_lt h2]
    · rw [ite_eq_right h2, ite_eq_right h2]
  -- comparison zero tests
  have h17 : D.Holds (passS17 avoid variation D.q D.d D.r D.c) (passB15 D.q) := by
    unfold passS17
    refine D.holds_regStage h16 (regStage_width_ge _ _ _ _ _ _) (by pomega) ?_
    intro read hr x hx
    have hx' : x < 2 * 1 := by pomega
    obtain ⟨h1, h2⟩ := bank_read (balancedDisjunction D.q) 2 1
      (fun s j => .copy (passB13 D.q + s * 2 ^ D.q + j)) read
      (fun s j => modularBit (D.cw s) j)
      (fun s hs j => by
        show read _ = _
        rw [hr _ (by have := D.mul_add_lt (n := 4) (k := s) (by omega) j.isLt; pomega),
          Nat.add_assoc,
          D.ideal_segCmp (D.mul_add_lt (by omega) j.isLt), D.segCmp_at j.isLt]
        rfl)
      Nat.one_le_two_pow hx'
    refine ⟨h1, h2.trans ?_⟩
    rw [Nat.div_one, Nat.mod_one, D.ideal_nz (by omega)]
    exact (LayerSchedule.eval_eq_contents (balancedDisjunction D.q) _ 0).symm.trans
      (balancedDisjunction_eval _)
  -- negated conditions
  unfold passS18
  refine D.holds_regStage h17 (regStage_width_ge _ _ _ _ _ _) (by pomega) ?_
  intro read hr x hx
  have hx' : x < 16 := by pomega
  refine ⟨hx', ?_⟩
  refine (bitSource_contents _ ⟨x, hx'⟩).trans ?_
  rw [D.ideal_y hx']
  show (passYGate D.q x).eval read = _
  have hN1 : 2 ^ D.q - 1 < 2 ^ D.q := by omega
  unfold passYGate y
  split_ifs with h0 h1 h2 h3 h4
  · show (!(read _)) = _
    rw [hr _ (by pomega), Nat.add_assoc, D.ideal_seg1 (D.mul_add_lt (by omega) hN1),
      D.seg1_at hN1]
  · show (!(read _)) = _
    rw [hr _ (by pomega), Nat.add_assoc, D.ideal_seg1 (D.mul_add_lt (by omega) hN1),
      D.seg1_at hN1]
  · show (!(read _)) = _
    rw [hr _ (by pomega), D.ideal_avoid (by omega)]
  · show read _ = _
    rw [hr _ (by pomega), D.ideal_nz (by omega)]
  · show read _ = _
    have h5 : 2 + (x - 13) < 4 := by omega
    rw [hr _ (by have := D.mul_add_lt h5 hN1; pomega), Nat.add_assoc,
      D.ideal_segCmp (D.mul_add_lt h5 hN1), D.segCmp_at hN1]
  · rfl

/-- The final disjunction extends ideal register agreement through the combined failure flag. -/
theorem holds_S19 (h18 : D.Holds (passS18 avoid variation D.q D.d D.r D.c) (passB16 D.q)) :
    D.Holds (passS19 avoid variation D.q D.d D.r D.c) (passB16 D.q + 1) := by
  unfold passS19
  refine D.holds_regStage h18 (regStage_width_ge _ _ _ _ _ _) (by omega) ?_
  intro read hr x hx
  have hx0 : x = 0 := by omega
  subst hx0
  refine ⟨Nat.one_le_two_pow, ?_⟩
  refine (LayerSchedule.eval_eq_contents (balancedDisjunction 4) _ 0).symm.trans ?_
  rw [balancedDisjunction_eval, Nat.add_zero, D.ideal_orv]
  unfold orv
  apply decide_eq_decide.mpr
  refine exists_congr fun j => ?_
  show read _ = true ↔ _
  rw [hr _ (by have := j.isLt; pomega), D.ideal_y j.isLt]

end Stages

/-! ## Output -/

/-- The output bits of the pass block. -/
noncomputable def outBit (j : ℕ) : Bool :=
  if j = 0 then !D.orv
  else if j < 1 + 3 * 2 ^ D.q then passRB D.q (centerFraction D.c D.m) (j - 1)
  else if j - (1 + 3 * 2 ^ D.q) < 2 ^ D.q then
    passWB ((D.band : ℕ) : PassWord D.q) (j - (1 + 3 * 2 ^ D.q))
  else if j - (1 + 3 * 2 ^ D.q) < 2 * 2 ^ D.q then
    passWB ((D.cnt 4 : ℕ) : PassWord D.q) (j - (1 + 3 * 2 ^ D.q) - 2 ^ D.q)
  else passWB ((D.cnt 5 : ℕ) : PassWord D.q) (j - (1 + 3 * 2 ^ D.q) - 2 * 2 ^ D.q)

/-- The output route reads the prescribed selection bit from the completed ideal register file. -/
theorem outGate_bit (hF : D.WordFits) {read : ℕ → Bool} (hr : D.Reads read (passB16 D.q + 1))
    {j : ℕ} (hj : j < neffSelectionWidth D.q) : (passOutGate D.q D.c j).eval read = D.outBit j := by
  unfold passOutGate outBit
  by_cases h0 : j = 0
  · rw [ite_eq_left h0, ite_eq_left h0]
    show (!(read _)) = _
    rw [hr _ (by omega), D.ideal_orv]
  rw [ite_eq_right h0, ite_eq_right h0]
  by_cases h1 : j < 1 + 3 * 2 ^ D.q
  · rw [ite_eq_left h1, ite_eq_left h1]
    exact D.center_bit (hr.mono (by pomega)) (by omega) hF
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : j < 1 + 3 * 2 ^ D.q + 2 ^ D.q
  · rw [ite_eq_left h2, ite_eq_left (show j - (1 + 3 * 2 ^ D.q) < 2 ^ D.q by omega)]
    show read _ = _
    rw [hr _ (by pomega), D.ideal_band (by omega)]
    congr 1
    omega
  rw [ite_eq_right h2, ite_eq_right (show ¬ (j - (1 + 3 * 2 ^ D.q) < 2 ^ D.q) by omega)]
  have hN : 0 < 2 ^ D.q := Nat.two_pow_pos _
  by_cases h3 : j < 1 + 3 * 2 ^ D.q + 2 * 2 ^ D.q
  · rw [ite_eq_left h3, ite_eq_left (show j - (1 + 3 * 2 ^ D.q) < 2 * 2 ^ D.q by omega)]
    show read _ = _
    have hb : j - 1 - 3 * 2 ^ D.q - 2 ^ D.q < 2 ^ D.q := by omega
    rw [hr _ (by have := D.mul_add_lt (n := 6) (k := 4) (by omega) hb; pomega), Nat.add_assoc,
      D.ideal_segCnt (D.mul_add_lt (by omega) hb), D.segCnt_at hb]
    congr 1
    omega
  · rw [ite_eq_right h3, ite_eq_right (show ¬ (j - (1 + 3 * 2 ^ D.q) < 2 * 2 ^ D.q) by omega)]
    show read _ = _
    have hb : j - 1 - 3 * 2 ^ D.q - 2 * 2 ^ D.q < 2 ^ D.q := by
      unfold neffSelectionWidth at hj
      omega
    rw [hr _ (by have := D.mul_add_lt (n := 6) (k := 5) (by omega) hb; pomega), Nat.add_assoc,
      D.ideal_segCnt (D.mul_add_lt (by omega) hb), D.segCnt_at hb]
    congr 1
    omega

/-- The whole block on the register-file input. -/
theorem passBlock_ideal (hF : D.WordFits) {avoid variation : ℕ → ℕ → LayerSchedule}
    (h12 : D.Holds (passS12 avoid variation D.q D.d D.r D.c) (passB10 D.q)) {j : ℕ}
    (hj : j < neffSelectionWidth D.q) :
    (passBlock avoid variation D.q D.d D.r D.c).contents (fun i => D.ideal i.val)
      (passBlock avoid variation D.q D.d D.r D.c).depth j = D.outBit j := by
  have h19 := D.holds_S19 (D.holds_S18 h12 hF)
  unfold passBlock
  rw [LayerSchedule.routeInto_contents]
  refine (bitSource_contents _ ⟨j, hj⟩).trans ?_
  exact D.outGate_bit hF (fun a ha => h19 a ha) hj

/-- The pass inputs are the first registers of the register file. -/
theorem passInputs_eq (i : Fin (scaledPolynomialRecordWidth D.q + 2 * 2 ^ D.q)) :
    passInputs (q := D.q) D.node D.m D.band i = D.ideal i.val := by
  unfold passInputs LayerSchedule.carryInputs
  by_cases h1 : i.val < scaledPolynomialRecordWidth D.q
  · rw [dite_eq_left (show i.val < (bitSource (scaledPolynomialRecordWidth D.q)).width from h1),
      D.ideal_rec h1]
    exact bitSource_contents _ ⟨i.val, h1⟩
  rw [dite_eq_right (show ¬ (i.val < (bitSource (scaledPolynomialRecordWidth D.q)).width) from h1)]
  unfold carryInputs
  by_cases h2 : i.val - scaledPolynomialRecordWidth D.q < 2 ^ D.q
  · rw [dite_eq_left h2]
    have e : i.val = scaledPolynomialRecordWidth D.q + (i.val - scaledPolynomialRecordWidth
      D.q) := by
      omega
    conv_rhs => rw [e]
    rw [D.ideal_m h2]
    rfl
  · rw [dite_eq_right h2]
    have h3 : i.val - scaledPolynomialRecordWidth D.q - 2 ^ D.q < 2 ^ D.q := by omega
    have e : i.val = scaledPolynomialRecordWidth D.q + 2 ^ D.q +
        (i.val - scaledPolynomialRecordWidth D.q - 2 ^ D.q) := by omega
    conv_rhs => rw [e]
    rw [D.ideal_band h3]
    rfl

end PassData

end RelativizedClasses
