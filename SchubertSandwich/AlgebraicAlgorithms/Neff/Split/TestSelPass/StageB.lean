import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelPass.StageA

/-! # Tests selection, pass block: line gadgets, triangle words, band test -/

namespace RelativizedClasses

open Complexity PolynomialSystems

namespace PassData

variable (D : PassData)

/-- An addressed edge, endpoint, and bit recover the corresponding variation word bit. -/
theorem segVar_at {β t j : ℕ} (ht : t < 2) (hj : j < 2 ^ D.q) :
    D.segVar (β * (2 * 2 ^ D.q) + t * 2 ^ D.q + j) = passWB (D.vw β t) j := by
  unfold segVar
  have hy : t * 2 ^ D.q + j < 2 * 2 ^ D.q := by
    have : t * 2 ^ D.q ≤ 1 * 2 ^ D.q := Nat.mul_le_mul_right _ (by omega)
    omega
  have e : β * (2 * 2 ^ D.q) + t * 2 ^ D.q + j = (2 * β + t) * 2 ^ D.q + j := by ring
  rw [Nat.add_assoc, pdiv hy, pmod hy, pdiv hj, ← Nat.add_assoc, e, pmod hj]

/-- An addressed edge and bit recover its first oriented difference word bit. -/
theorem segL1_at {k b : ℕ} (hb : b < 2 ^ D.q) : D.segL1 (k * 2 ^ D.q + b) = passWB (D.l1 k) b := by
  unfold segL1; rw [pdiv hb, pmod hb]

/-- An addressed triangle and bit recover its partial difference word bit. -/
theorem segL2_at {k b : ℕ} (hb : b < 2 ^ D.q) : D.segL2 (k * 2 ^ D.q + b) = passWB (D.l2 k) b := by
  unfold segL2; rw [pdiv hb, pmod hb]

/-- An addressed triangle and bit recover its final variation word bit. -/
theorem segT_at {k b : ℕ} (hb : b < 2 ^ D.q) : D.segT (k * 2 ^ D.q + b) = passWB (D.tw k) b := by
  unfold segT; rw [pdiv hb, pmod hb]

/-- Every first avoidance point lies within the fifteen point addresses. -/
theorem passAvoidA_lt (i : ℕ) : passAvoidA i < 15 := by unfold passAvoidA; split_ifs <;> omega
/-- The second endpoint of each avoidance segment is a valid point address. -/
theorem passAvoidB_lt {i : ℕ} (hi : i < 9) : passAvoidB i < 15 := by
  unfold passAvoidB; split_ifs <;> omega
/-- The starting endpoint of each addressed triangle edge is a valid point address. -/
theorem passEdgeA_lt {β : ℕ} (hβ : β < 18) : passEdgeA β < 15 := by
  unfold passEdgeA passTriB passTriC; split_ifs <;> omega
/-- The terminal endpoint of each addressed triangle edge is a valid point address. -/
theorem passEdgeB_lt {β : ℕ} (hβ : β < 18) : passEdgeB β < 15 := by
  unfold passEdgeB passTriB passTriC; split_ifs <;> omega

/-! ## Segment tests -/

/-- The segment-test bank extends agreement with the ideal file through the nine avoidance flags. -/
theorem holds_S7 (hF : D.WordFits) {avoid : ℕ → ℕ → LayerSchedule}
    (hlit : (avoid D.q D.d).literalCount = scaledPolynomialRecordWidth D.q + 2 * (3 * 2 ^ D.q))
    (hres : 1 ≤ (avoid D.q D.d).resultCount)
    (hA : ∀ i < 9, (avoid D.q D.d).contents
      (fun j => lineTestInputs D.node (D.point (passAvoidA i)) (D.point (passAvoidB i))
        (Fin.cast hlit j)) (avoid D.q D.d).depth 0 = D.avoidVal i) :
    D.Holds (passS7 avoid D.q D.d D.r D.c) (passB5 D.q) := by
  unfold passS7
  have hw := D.passSV_width 4
  refine D.holds_regStage (D.holds_S6 hF) (by pomega) (by pomega) ?_
  intro read hr x hx
  have hx' : x < 9 * 1 := by pomega
  obtain ⟨h1, h2⟩ := bank_read (avoid D.q D.d) 9 1
    (fun i j => passLineGate D.q D.c (passAvoidA i) (passAvoidB i) j) read
    (fun i j => lineTestInputs D.node (D.point (passAvoidA i)) (D.point (passAvoidB i))
      (Fin.cast hlit j))
    (fun i hi j => D.line_bit hr (passAvoidA_lt i) (passAvoidB_lt hi) (hlit ▸ j.isLt) hF)
    (hres.trans (avoid D.q D.d).resultCount_le) hx'
  refine ⟨h1, h2.trans ?_⟩
  rw [Nat.div_one, Nat.mod_one, hA x (by omega), D.ideal_avoid (by omega)]

/-! ## Contour variations -/

/-- The variation bank extends agreement through the pairs of endpoint variation words. -/
theorem holds_S8 (hF : D.WordFits) {avoid variation : ℕ → ℕ → LayerSchedule}
    (hlit : (avoid D.q D.d).literalCount = scaledPolynomialRecordWidth D.q + 2 * (3 * 2 ^ D.q))
    (hres : 1 ≤ (avoid D.q D.d).resultCount)
    (hA : ∀ i < 9, (avoid D.q D.d).contents
      (fun j => lineTestInputs D.node (D.point (passAvoidA i)) (D.point (passAvoidB i))
        (Fin.cast hlit j)) (avoid D.q D.d).depth 0 = D.avoidVal i)
    (hlitV : (variation D.q D.d).literalCount =
      scaledPolynomialRecordWidth D.q + 2 * (3 * 2 ^ D.q))
    (hresV : 2 * 2 ^ D.q ≤ (variation D.q D.d).resultCount)
    (hV : ∀ β < 18, ∀ t < 2, ∀ b < 2 ^ D.q, (variation D.q D.d).contents
      (fun j => lineTestInputs D.node (D.point (passEdgeA β)) (D.point (passEdgeB β))
        (Fin.cast hlitV j)) (variation D.q D.d).depth (t * 2 ^ D.q + b) = passWB (D.vw β t) b) :
    D.Holds (passS8 avoid variation D.q D.d D.r D.c) (passB6 D.q) := by
  unfold passS8
  refine D.holds_regStage (D.holds_S7 hF hlit hres hA) (regStage_width_ge _ _ _ _ _ _)
    (by pomega) ?_
  intro read hr x hx
  have hx' : x < 18 * (2 * 2 ^ D.q) := by pomega
  obtain ⟨h1, h2⟩ := bank_read (variation D.q D.d) 18 (2 * 2 ^ D.q)
    (fun β j => passLineGate D.q D.c (passEdgeA β) (passEdgeB β) j) read
    (fun β j => lineTestInputs D.node (D.point (passEdgeA β)) (D.point (passEdgeB β))
      (Fin.cast hlitV j))
    (fun β hβ j => D.line_bit (hr.mono (by pomega)) (passEdgeA_lt hβ) (passEdgeB_lt hβ)
      (hlitV ▸ j.isLt) hF)
    (hresV.trans (variation D.q D.d).resultCount_le) hx'
  refine ⟨h1, h2.trans ?_⟩
  have hN : 0 < 2 ^ D.q := Nat.two_pow_pos _
  have hβ : x / (2 * 2 ^ D.q) < 18 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hx'
  have ht : x % (2 * 2 ^ D.q) / 2 ^ D.q < 2 :=
    (Nat.div_lt_iff_lt_mul hN).mpr (Nat.mod_lt _ (by omega))
  have hb : x % 2 ^ D.q < 2 ^ D.q := Nat.mod_lt _ hN
  have e : x % (2 * 2 ^ D.q) = x % (2 * 2 ^ D.q) / 2 ^ D.q * 2 ^ D.q + x % 2 ^ D.q := by
    conv_lhs => rw [← Nat.div_add_mod' (x % (2 * 2 ^ D.q)) (2 ^ D.q)]
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_left _ 2)]
  rw [e, hV _ hβ _ ht _ hb]
  have ex : x = x / (2 * 2 ^ D.q) * (2 * 2 ^ D.q) + x % (2 * 2 ^ D.q) / 2 ^ D.q * 2 ^ D.q +
      x % 2 ^ D.q := by
    rw [Nat.add_assoc, ← e, Nat.div_add_mod']
  have hx2 : x < 36 * 2 ^ D.q := by omega
  rw [D.ideal_segVar hx2]
  conv_rhs => rw [ex]
  rw [D.segVar_at ht hb]

/-! ## Triangle words -/

/-- The first edge subtraction bank stores each oriented variation difference in the ideal file. -/
theorem holds_S9 (hF : D.WordFits) {avoid variation : ℕ → ℕ → LayerSchedule}
    (hlit : (avoid D.q D.d).literalCount = scaledPolynomialRecordWidth D.q + 2 * (3 * 2 ^ D.q))
    (hres : 1 ≤ (avoid D.q D.d).resultCount)
    (hA : ∀ i < 9, (avoid D.q D.d).contents
      (fun j => lineTestInputs D.node (D.point (passAvoidA i)) (D.point (passAvoidB i))
        (Fin.cast hlit j)) (avoid D.q D.d).depth 0 = D.avoidVal i)
    (hlitV : (variation D.q D.d).literalCount =
      scaledPolynomialRecordWidth D.q + 2 * (3 * 2 ^ D.q))
    (hresV : 2 * 2 ^ D.q ≤ (variation D.q D.d).resultCount)
    (hV : ∀ β < 18, ∀ t < 2, ∀ b < 2 ^ D.q, (variation D.q D.d).contents
      (fun j => lineTestInputs D.node (D.point (passEdgeA β)) (D.point (passEdgeB β))
        (Fin.cast hlitV j)) (variation D.q D.d).depth (t * 2 ^ D.q + b) = passWB (D.vw β t) b) :
    D.Holds (passS11 avoid variation D.q D.d D.r D.c) (passB9 D.q) := by
  have h8 := D.holds_S8 hF hlit hres hA hlitV hresV hV
  -- L1
  have h9 : D.Holds (passS9 avoid variation D.q D.d D.r D.c) (passB7 D.q) := by
    unfold passS9
    refine D.holds_regStage h8 (regStage_width_ge _ _ _ _ _ _) (by pomega) ?_
    intro read hr x hx
    have hx' : x < 18 * 2 ^ D.q := by pomega
    have hg : ∀ β < 18, ∀ j < 2 * 2 ^ D.q, (passL1Gate D.q β j).eval read =
        if j < 2 ^ D.q then passWB (D.vw β (if β % 3 = 0 then 1 else 0)) j
        else passWB (D.vw β (if β % 3 = 0 then 0 else 1)) (j - 2 ^ D.q) := by
      intro β hβ j hj
      unfold passL1Gate
      have hβ2 : β * (2 * 2 ^ D.q) + 2 * 2 ^ D.q ≤ 36 * 2 ^ D.q := by
        have : (β + 1) * (2 * 2 ^ D.q) ≤ 18 * (2 * 2 ^ D.q) := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at this
        omega
      by_cases h1 : j < 2 ^ D.q
      · rw [ite_eq_left h1, ite_eq_left h1]
        show read _ = _
        have e : (if β % 3 = 0 then 2 ^ D.q else 0) =
            (if β % 3 = 0 then 1 else 0) * 2 ^ D.q := by split_ifs <;> simp
        have ht : (if β % 3 = 0 then 1 else 0) < 2 := by split_ifs <;> omega
        have hle : (if β % 3 = 0 then 1 else 0) * 2 ^ D.q + j < 2 * 2 ^ D.q := by
          have : (if β % 3 = 0 then 1 else 0) * 2 ^ D.q ≤ 1 * 2 ^ D.q :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        rw [e, hr _ (by pomega), Nat.add_assoc, Nat.add_assoc, D.ideal_segVar (by omega),
          ← Nat.add_assoc, D.segVar_at ht h1]
      · rw [ite_eq_right h1, ite_eq_right h1]
        show read _ = _
        have h1' : j - 2 ^ D.q < 2 ^ D.q := by omega
        have e : (if β % 3 = 0 then 0 else 2 ^ D.q) =
            (if β % 3 = 0 then 0 else 1) * 2 ^ D.q := by split_ifs <;> simp
        have ht : (if β % 3 = 0 then 0 else 1) < 2 := by split_ifs <;> omega
        have hle : (if β % 3 = 0 then 0 else 1) * 2 ^ D.q + (j - 2 ^ D.q) < 2 * 2 ^ D.q := by
          have : (if β % 3 = 0 then 0 else 1) * 2 ^ D.q ≤ 1 * 2 ^ D.q :=
            Nat.mul_le_mul_right _ (by omega)
          omega
        rw [e, hr _ (by pomega), Nat.add_assoc, Nat.add_assoc, D.ideal_segVar (by omega),
          ← Nat.add_assoc, D.segVar_at ht h1']
    obtain ⟨h1, h2⟩ := subBank_read (n := 18) (passL1Gate D.q) read
      (fun β => D.vw β (if β % 3 = 0 then 1 else 0))
      (fun β => D.vw β (if β % 3 = 0 then 0 else 1)) hg hx'
    refine ⟨h1, h2.trans ?_⟩
    rw [D.ideal_segL1 hx']
    unfold segL1 l1
    split_ifs <;> rfl
  -- L2
  have h10 : D.Holds (passS10 avoid variation D.q D.d D.r D.c) (passB8 D.q) := by
    unfold passS10
    refine D.holds_regStage h9 (regStage_width_ge _ _ _ _ _ _) (by pomega) ?_
    intro read hr x hx
    have hx' : x < 6 * 2 ^ D.q := by pomega
    have hg : ∀ τ < 6, ∀ j < 2 * 2 ^ D.q, (passL2Gate D.q τ j).eval read =
        if j < 2 ^ D.q then passWB (D.l1 (3 * τ)) j
        else passWB (D.l1 (3 * τ + 1)) (j - 2 ^ D.q) := by
      intro τ hτ j hj
      unfold passL2Gate
      by_cases h1 : j < 2 ^ D.q
      · rw [ite_eq_left h1, ite_eq_left h1]
        show read _ = _
        have hlt : 3 * τ * 2 ^ D.q + j < 18 * 2 ^ D.q := by
          have : (3 * τ + 1) * 2 ^ D.q ≤ 18 * 2 ^ D.q := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.succ_mul] at this
          omega
        rw [hr _ (by pomega), Nat.add_assoc, D.ideal_segL1 hlt, D.segL1_at h1]
      · rw [ite_eq_right h1, ite_eq_right h1]
        show read _ = _
        have h1' : j - 2 ^ D.q < 2 ^ D.q := by omega
        have hlt : (3 * τ + 1) * 2 ^ D.q + (j - 2 ^ D.q) < 18 * 2 ^ D.q := by
          have : (3 * τ + 2) * 2 ^ D.q ≤ 18 * 2 ^ D.q := Nat.mul_le_mul_right _ (by omega)
          rw [show 3 * τ + 2 = (3 * τ + 1) + 1 by omega, Nat.succ_mul] at this
          omega
        rw [hr _ (by pomega), Nat.add_assoc, D.ideal_segL1 hlt, D.segL1_at h1']
    obtain ⟨h1, h2⟩ := subBank_read (n := 6) (passL2Gate D.q) read
      (fun τ => D.l1 (3 * τ)) (fun τ => D.l1 (3 * τ + 1)) hg hx'
    refine ⟨h1, h2.trans ?_⟩
    rw [D.ideal_segL2 hx']
    rfl
  -- T
  unfold passS11
  refine D.holds_regStage h10 (regStage_width_ge _ _ _ _ _ _) (by pomega) ?_
  intro read hr x hx
  have hx' : x < 6 * 2 ^ D.q := by pomega
  have hg : ∀ τ < 6, ∀ j < 2 * 2 ^ D.q, (passTGate D.q τ j).eval read =
      if j < 2 ^ D.q then passWB (D.l2 τ) j
      else passWB (D.l1 (3 * τ + 2)) (j - 2 ^ D.q) := by
    intro τ hτ j hj
    unfold passTGate
    by_cases h1 : j < 2 ^ D.q
    · rw [ite_eq_left h1, ite_eq_left h1]
      show read _ = _
      have hlt : τ * 2 ^ D.q + j < 6 * 2 ^ D.q := by
        have : (τ + 1) * 2 ^ D.q ≤ 6 * 2 ^ D.q := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.succ_mul] at this
        omega
      rw [hr _ (by pomega), Nat.add_assoc, D.ideal_segL2 hlt, D.segL2_at h1]
    · rw [ite_eq_right h1, ite_eq_right h1]
      show read _ = _
      have h1' : j - 2 ^ D.q < 2 ^ D.q := by omega
      have hlt : (3 * τ + 2) * 2 ^ D.q + (j - 2 ^ D.q) < 18 * 2 ^ D.q := by
        have : (3 * τ + 3) * 2 ^ D.q ≤ 18 * 2 ^ D.q := Nat.mul_le_mul_right _ (by omega)
        rw [show 3 * τ + 3 = (3 * τ + 2) + 1 by omega, Nat.succ_mul] at this
        omega
      rw [hr _ (by pomega), Nat.add_assoc, D.ideal_segL1 hlt, D.segL1_at h1']
  obtain ⟨h1, h2⟩ := subBank_read (n := 6) (passTGate D.q) read
    (fun τ => D.l2 τ) (fun τ => D.l1 (3 * τ + 2)) hg hx'
  refine ⟨h1, h2.trans ?_⟩
  rw [D.ideal_segT hx']
  rfl

/-! ## Band test -/

/-- The band disjunction extends agreement through the nonzero band flag. -/
theorem holds_S12 {avoid variation : ℕ → ℕ → LayerSchedule}
    (h11 : D.Holds (passS11 avoid variation D.q D.d D.r D.c) (passB9 D.q)) :
    D.Holds (passS12 avoid variation D.q D.d D.r D.c) (passB10 D.q) := by
  unfold passS12
  refine D.holds_regStage h11 (regStage_width_ge _ _ _ _ _ _) (by pomega) ?_
  intro read hr x hx
  have hx0 : x = 0 := by pomega
  subst hx0
  refine ⟨Nat.one_le_two_pow, ?_⟩
  refine (LayerSchedule.eval_eq_contents (balancedDisjunction D.q) _ 0).symm.trans ?_
  rw [balancedDisjunction_eval, Nat.add_zero, D.ideal_nzb]
  unfold nzb
  apply decide_eq_decide.mpr
  refine exists_congr fun j => ?_
  show read _ = true ↔ _
  rw [hr _ (by pomega), D.ideal_band j.isLt]
  rfl

end PassData

end RelativizedClasses
