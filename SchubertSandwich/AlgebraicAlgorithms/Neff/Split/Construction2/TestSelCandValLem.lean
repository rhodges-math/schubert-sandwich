import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Construction2.TestSelCandVals

/-! # Candidate bank: operand values, flags and gates of the slot program -/

namespace RelativizedClasses

open Complexity Polynomial PolynomialSystems
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-! ## Operands -/

/-- The slot's constant source has integer value equal to its displacement sign. -/
theorem slotSigma_value (A : ℕ → ℤ) (D : ℤ) (val : ℕ → ℤ) (s : ℕ) :
    (slotSigma s).value A D val = sigmaVal s := by
  unfold slotSigma sigmaVal
  split_ifs <;> rfl

/-- The slot's offset source evaluates to the chosen grid displacement. -/
theorem slotOff_value (A : ℕ → ℤ) (D : ℤ) (val : ℕ → ℤ) (s : ℕ) :
    (slotOff s).value A D val = offVal s := by
  unfold slotOff offVal
  split_ifs <;> rfl

/-- The quotient numerator source reads the mean or shifted-root numerator for this slot. -/
theorem slotNum_value (A : ℕ → ℤ) (D : ℤ) (rec : GaussianScaledPolynomial) (q d r c s : ℕ) :
    (slotNum s).value A D (candVal rec q d r c s) = numVal rec q d r c s := by
  unfold slotNum numVal
  split_ifs <;> rfl

/-- The quotient denominator source reads the mean or shifted-root denominator for this slot. -/
theorem slotDen_value (A : ℕ → ℤ) (D : ℤ) (rec : GaussianScaledPolynomial) (q d r c s : ℕ) :
    (slotDen s).value A D (candVal rec q d r c s) = denVal rec q d r c s := by
  unfold slotDen denVal
  split_ifs <;> rfl

/-- The constant displacement sign is a valid operand source. -/
theorem slotSigma_ok (q k s : ℕ) : (slotSigma s).ok q k := by
  unfold slotSigma
  split_ifs <;> trivial

/-- The constant grid offset is a valid operand source. -/
theorem slotOff_ok (q k s : ℕ) : (slotOff s).ok q k := by
  unfold slotOff
  split_ifs <;> trivial

/-- Once register twenty is available the selected numerator is a valid source. -/
theorem slotNum_ok {q k : ℕ} (s : ℕ) (hk : 20 < k) : (slotNum s).ok q k := by
  unfold slotNum
  split_ifs
  · exact hk
  · show 18 < k
    omega

/-- Once register twenty-one is available the selected denominator is a valid source. -/
theorem slotDen_ok {q k : ℕ} (s : ℕ) (hk : 21 < k) : (slotDen s).ok q k := by
  unfold slotDen
  split_ifs
  · exact hk
  · show 19 < k
    omega

/-! ## Flags -/

/-- The sign flag selects the first branch exactly on a negative register value. -/
theorem ite_flag_top (val : ℕ → ℤ) (i : ℕ) (x y : ℤ) :
    (if (Flag.top i).sem val then x else y) = if val i < 0 then x else y := by
  by_cases h : val i < 0
  · rw [ite_eq_left (show (Flag.top i).sem val from h), ite_eq_left h]
  · rw [ite_eq_right (show ¬ (Flag.top i).sem val from h), ite_eq_right h]

/-- The low-bit flag selects the first branch exactly when its register value is one. -/
theorem ite_flag_bit0 (val : ℕ → ℤ) (i : ℕ) (x y : ℤ) :
    (if (Flag.bit0 i).sem val then x else y) = if val i = 1 then x else y := by
  by_cases h : val i = 1
  · rw [ite_eq_left (show (Flag.bit0 i).sem val from h), ite_eq_left h]
  · rw [ite_eq_right (show ¬ (Flag.bit0 i).sem val from h), ite_eq_right h]

/-! ## Reading registers -/

/-- An in-range register address reads the corresponding modular word bit. -/
theorem armRead_reg {q k i b : ℕ} (base : ℕ → Bool) (val : ℕ → ℤ) (hi : i < k) (hb : b < 2 ^ q) :
    armRead q base val k (recordWidth q + i * 2 ^ q + b) = modularBit ((val i : ℤ) : Word q) ⟨b,
      hb⟩ := by
  have hn : 0 < 2 ^ q := Nat.two_pow_pos q
  have hlt : recordWidth q + i * 2 ^ q + b < recordWidth q + k * 2 ^ q := by
    have : (i + 1) * 2 ^ q ≤ k * 2 ^ q := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul] at this; omega
  unfold armRead fileRead
  rw [ite_eq_right (by omega), ite_eq_left hlt]
  have e1 : (recordWidth q + i * 2 ^ q + b - recordWidth q) / 2 ^ q = i := by
    rw [show recordWidth q + i * 2 ^ q + b - recordWidth q = b + 2 ^ q * i by ring_nf; omega,
      Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt hb, Nat.zero_add]
  have e2 : (recordWidth q + i * 2 ^ q + b - recordWidth q) % 2 ^ q = b := by
    rw [show recordWidth q + i * 2 ^ q + b - recordWidth q = b + 2 ^ q * i by ring_nf; omega,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]
  rw [e1, e2, wordFile, dite_eq_left hb]

/-- The low bit of an existing word is read at its register base address. -/
theorem armRead_reg0 {q k i : ℕ} (base : ℕ → Bool) (val : ℕ → ℤ) (hi : i < k) :
    armRead q base val k (recordWidth q + i * 2 ^ q) =
      modularBit ((val i : ℤ) : Word q) ⟨0, Nat.two_pow_pos q⟩ := by
  have h := armRead_reg base val hi (Nat.two_pow_pos q)
  rwa [Nat.add_zero] at h

/-- A zero-or-one word has a set bit exactly at position zero when its value is one. -/
theorem modularBit_01 {q : ℕ} {x : ℤ} (hx : x = 0 ∨ x = 1) (b : ℕ) (hb : b < 2 ^ q) :
    modularBit ((x : ℤ) : Word q) ⟨b, hb⟩ = (decide (b = 0) && decide (x = 1)) := by
  rcases hx with rfl | rfl
  · simp [modularBit]
  · rw [Int.cast_one, modularBit_one]
    simp

/-- Every bit of the integer zero word is false. -/
theorem modularBit_zero_int {q : ℕ} (b : ℕ) (hb : b < 2 ^ q) :
    modularBit (((0 : ℤ) : ℤ) : Word q) ⟨b, hb⟩ = false := by
  simp [modularBit]

/-- The integer encoding of a proposition is zero or one. -/
theorem ite_01 (p : Prop) [Decidable p] : ((if p then 1 else 0 : ℤ) = 0 ∨ (if p then 1 else
    0 : ℤ) = 1) := by
  by_cases h : p
  · right; rw [ite_eq_left h]
  · left; rw [ite_eq_right h]

/-- The integer encoding is one exactly when the proposition holds. -/
theorem ite_eq_one (p : Prop) [Decidable p] : (if p then 1 else 0 : ℤ) = 1 ↔ p := by
  by_cases h : p
  · simp [h]
  · simp [h]

/-! ## Flag values -/

section Gates

variable (rec : GaussianScaledPolynomial) (q d r c s : ℕ)

/-- The first remainder row validity word is zero or one. -/
theorem cv0_01 : cv0 rec q d r c s = 0 ∨ cv0 rec q d r c s = 1 := ite_01 _

/-- The following remainder row validity word is zero or one. -/
theorem cv3_01 : cv3 rec q d r c s = 0 ∨ cv3 rec q d r c s = 1 := by
  unfold cv3
  split_ifs <;> simp

/-- The combined row validity word is zero or one. -/
theorem cv6_01 : cv6 rec q d r c s = 0 ∨ cv6 rec q d r c s = 1 := ite_01 _

/-- The central evaluation's nonzero word is zero or one. -/
theorem cv37_01 : cv37 rec q d r c s = 0 ∨ cv37 rec q d r c s = 1 := ite_01 _

/-- The central-right product's nonzero word is zero or one. -/
theorem cv38_01 : cv38 rec q d r c s = 0 ∨ cv38 rec q d r c s = 1 := ite_01 _

/-- The central-left product's nonzero word is zero or one. -/
theorem cv39_01 : cv39 rec q d r c s = 0 ∨ cv39 rec q d r c s = 1 := ite_01 _

/-- The final slot validity word is zero or one. -/
theorem cv45_01 : cv45 rec q d r c s = 0 ∨ cv45 rec q d r c s = 1 := ite_01 _

/-- The combined gate writes the correct bits of the two-row validity flag. -/
theorem gateBoth_spec (base : ℕ → Bool) :
    ∀ b (hb : b < 2 ^ q), (gateBoth q b).eval (armRead q base (candVal rec q d r c s) 6) =
      modularBit ((candVal rec q d r c s 6 : ℤ) : Word q) ⟨b, hb⟩ := by
  intro b hb
  rw [modularBit_01 (x := candVal rec q d r c s 6) (cv6_01 rec q d r c s) b hb]
  unfold gateBoth
  by_cases hb0 : b = 0
  · rw [ite_eq_left hb0]
    have h0 := armRead_reg0 (q := q) base (candVal rec q d r c s) (show 0 < 6 by norm_num)
    have h3 := armRead_reg0 (q := q) base (candVal rec q d r c s) (show 3 < 6 by norm_num)
    rw [Nat.zero_mul, Nat.add_zero] at h0
    show (armRead q base (candVal rec q d r c s) 6 (recordWidth q) &&
      armRead q base (candVal rec q d r c s) 6 (recordWidth q + 3 * 2 ^ q)) = _
    rw [h0, h3, modularBit_01 (x := candVal rec q d r c s 0) (cv0_01 rec q d r c s),
      modularBit_01 (x := candVal rec q d r c s 3) (cv3_01 rec q d r c s), ← Bool.decide_and]
    simp only [decide_true, Bool.true_and, hb0]
    change decide (cv0 rec q d r c s = 1 ∧ cv3 rec q d r c s = 1) =
      decide ((if cv0 rec q d r c s = 1 ∧ cv3 rec q d r c s = 1 then 1 else 0 : ℤ) = 1)
    simp only [ite_eq_one]
  · rw [ite_eq_right hb0]
    simp [AddressedGate.eval, hb0]

/-- The final validity gate outputs the bits of the candidate's applicability test. -/
theorem gateValid_spec (base : ℕ → Bool) :
    ∀ b (hb : b < 2 ^ q), (gateValid q d r c s b).eval (armRead q base (candVal rec q d r c s) 45) =
      modularBit ((candVal rec q d r c s 45 : ℤ) : Word q) ⟨b, hb⟩ := by
  intro b hb
  rw [modularBit_01 (x := candVal rec q d r c s 45) (cv45_01 rec q d r c s) b hb]
  change _ = (decide (b = 0) && decide ((if SlotStatic q d r c s ∧ (SlotMean s ∨ cv6 rec q
    d r c s = 1)
    then 1 else 0 : ℤ) = 1))
  simp only [ite_eq_one]
  unfold gateValid
  by_cases hb0 : b = 0
  · rw [ite_eq_left hb0]
    by_cases hst : SlotStatic q d r c s
    · rw [ite_eq_left hst]
      by_cases hm : SlotMean s
      · rw [ite_eq_left hm]
        simp [AddressedGate.eval, hb0, hst, hm]
      · rw [ite_eq_right hm]
        have h6 := armRead_reg0 (q := q) base (candVal rec q d r c s) (show 6 < 45 by norm_num)
        show armRead q base (candVal rec q d r c s) 45 (recordWidth q + 6 * 2 ^ q) = _
        rw [h6, modularBit_01 (x := candVal rec q d r c s 6) (cv6_01 rec q d r c s)]
        simp only [decide_true, Bool.true_and, hb0, hst, hm, true_and, false_or]
        rfl
    · rw [ite_eq_right hst]
      simp [AddressedGate.eval, hb0, hst]
  · rw [ite_eq_right hb0]
    simp [AddressedGate.eval, hb0]

/-- The output gate writes the final moved candidate or zero if no value passes. -/
theorem gateOut_spec (base : ℕ → Bool) :
    ∀ b (hb : b < 2 ^ q), (gateOut q b).eval (armRead q base (candVal rec q d r c s) 46) =
      modularBit ((candVal rec q d r c s 46 : ℤ) : Word q) ⟨b, hb⟩ := by
  intro b hb
  have h45 := armRead_reg0 (q := q) base (candVal rec q d r c s) (show 45 < 46 by norm_num)
  have h44 := armRead_reg (q := q) base (candVal rec q d r c s) (show 44 < 46 by norm_num) hb
  show (armRead q base (candVal rec q d r c s) 46 (recordWidth q + 45 * 2 ^ q) &&
    armRead q base (candVal rec q d r c s) 46 (recordWidth q + 44 * 2 ^ q + b)) = _
  rw [h45, h44, modularBit_01 (x := candVal rec q d r c s 45) (cv45_01 rec q d r c s)]
  simp only [decide_true, Bool.true_and]
  change _ = modularBit (((if cv45 rec q d r c s = 1 then cv44 rec q d r c s else 0 : ℤ)
    : ℤ) : Word q) _
  by_cases h : cv45 rec q d r c s = 1
  · rw [ite_eq_left h]
    simp only [show candVal rec q d r c s 45 = 1 from h, decide_true, Bool.true_and]
    rfl
  · rw [ite_eq_right h]
    simp only [show ¬ candVal rec q d r c s 45 = 1 from h, decide_false, Bool.false_and]
    exact (modularBit_zero_int b hb).symm

end Gates

end RelativizedClasses
