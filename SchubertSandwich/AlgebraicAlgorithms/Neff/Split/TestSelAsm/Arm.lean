import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelAsm.Read

/-! # Tests selection, assembly: the option arms on a node record -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- A bounded natural has the same addressed bits before and after casting to the modular word. -/
theorem modularBit_natCast_lt {q k : ℕ} (hk : k < 2 ^ q) (b : Fin (2 ^ q)) :
    modularBit ((k : ℕ) : Word q) b = k.testBit b.val := by
  unfold modularBit
  have hq : 2 ^ q ≤ 2 ^ (2 ^ q) := Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hk.trans_le hq)]

/-- Dividing a combined option address by the band capacity yields a valid candidate slot. -/
theorem slotOf_lt {q o : ℕ} (ho : o < 2 ^ selOptBits q) : o / 2 ^ q < 2 ^ candSlotBits q := by
  rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos q), ← pow_add]
  exact ho

/-- The candidate slot of an option slot. -/
def slotOf (q : ℕ) (o : Fin (2 ^ selOptBits q)) : Fin (2 ^ candSlotBits q) :=
  ⟨o.val / 2 ^ q, slotOf_lt o.isLt⟩

/-- A slot and a bit offset give an in-range packed address. -/
theorem slot_index_lt {q : ℕ} (s : Fin (2 ^ candSlotBits q)) {k : ℕ} (hk : k < 1 + 2 ^ q) :
    s.val * (1 + 2 ^ q) + k < 2 ^ candSlotBits q * (1 + 2 ^ q) := by
  have h1 : (s.val + 1) * (1 + 2 ^ q) ≤ 2 ^ candSlotBits q * (1 + 2 ^ q) :=
    Nat.mul_le_mul_right _ s.isLt
  rw [Nat.succ_mul] at h1
  omega

/-- An admissible band combines with the addressed integer to give the optional rational split. -/
theorem optionChoices_eq (q c d : ℕ) (slots : Fin (2 ^ candSlotBits q) → Option ℤ)
    (o : Fin (2 ^ selOptBits q)) :
    optionChoices q c d slots o =
      if o.val % 2 ^ q < 2 * d + 1 then
        (slots (slotOf q o)).map fun m : ℤ => (⟨(m : ℚ) / 2 ^ c, o.val % 2 ^ q⟩ : RationalNeffSplit)
      else none := by
  unfold optionChoices optionChoiceAt
  by_cases hb : o.val % 2 ^ q < 2 * d + 1
  · rw [dite_eq_left_of_eq_true (eq_true ⟨slotOf_lt o.isLt, hb⟩), ite_eq_left hb]
    rfl
  · rw [dite_eq_right_of_eq_false (eq_false (fun h => hb h.2)), ite_eq_right hb]

section

variable {cand pass : ℕ → ℕ → ℕ → ℕ → LayerSchedule}
  {slots : (q : ℕ) → ℚ[X] → ℕ → ℕ → Fin (2 ^ candSlotBits q) → Option ℤ}
  {cbits pbits : ℕ → ℕ → ℕ → ℕ → ℕ}
  (hC : CandGadget cand slots cbits) (hP : PassGadget pass pbits)
  {q d r c w : ℕ} {rec : GaussianScaledPolynomial} {P : ℚ[X]}
  (h2 : 2 ≤ d) (hd : P.natDegree = d) (hv : rec.value = P.map (algebraMap ℚ GaussianRational))
  (hn : rec.numerator.natDegree ≤ d) (hf : rec.FitsPrefix (d + 1) w) (hcb : cbits d r c w < 2 ^ q)

include hC h2 hd hv hn hf hcb

/-- The validity register of each candidate slot records whether that slot contains an integer. -/
theorem stage1_valid (s : Fin (2 ^ candSlotBits q)) :
    (selStage1 cand q d r c).contents (scaledPolynomialRecordBits rec)
        (selStage1 cand q d r c).depth (s.val * (1 + 2 ^ q)) = (slots q P r c s).isSome := by
  have hk : s.val * (1 + 2 ^ q) < (cand q d r c).width :=
    ((slot_index_lt s (k := 0) (by omega)).trans_le (hC.result q d r c)).trans_le
      (cand q d r c).resultCount_le
  rw [selStage1_cand cand q d r c _ (hC.literal q d r c) hk]
  exact (hC.eval q d r c w rec P h2 hd hv hn hf hcb s).1

/-- A candidate slot stores its signed integer word, with zero for an empty slot. -/
theorem stage1_word (s : Fin (2 ^ candSlotBits q)) (bit : Fin (2 ^ q)) :
    (selStage1 cand q d r c).contents (scaledPolynomialRecordBits rec)
        (selStage1 cand q d r c).depth (s.val * (1 + 2 ^ q) + 1 + bit.val) =
      modularBit (((slots q P r c s).getD 0 : ℤ) : Word q) bit := by
  have hk : s.val * (1 + 2 ^ q) + 1 + bit.val < (cand q d r c).width := by
    have h := slot_index_lt s (k := 1 + bit.val) (by omega)
    rw [← Nat.add_assoc] at h
    exact (h.trans_le (hC.result q d r c)).trans_le (cand q d r c).resultCount_le
  rw [selStage1_cand cand q d r c _ (hC.literal q d r c) hk]
  exact (hC.eval q d r c w rec P h2 hd hv hn hf hcb s).2 bit

omit hC h2 hd hv hn hf hcb in
/-- The first selection stage preserves the polynomial record after the candidate bank. -/
theorem stage1_record' {i : ℕ} (hi : i < scaledPolynomialRecordWidth q) :
    (selStage1 cand q d r c).contents (scaledPolynomialRecordBits rec)
        (selStage1 cand q d r c).depth ((cand q d r c).width + i) =
      scaledPolynomialRecordBits rec ⟨i, hi⟩ :=
  selStage1_record cand q d r c _ hi

include hP

/-- The arm literals of option `o` are the pass inputs of its center and band. -/
theorem arm_passInputs (o : Fin (2 ^ selOptBits q)) :
    (fun i : Fin (pass q d r c).literalCount =>
      (optGate q d (cand q d r c).width o.val i.val).eval
        ((selStage1 cand q d r c).contents (scaledPolynomialRecordBits rec)
          (selStage1 cand q d r c).depth)) =
      fun i => passInputs rec ((slots q P r c (slotOf q o)).getD 0) (o.val % 2 ^ q)
        (Fin.cast (hP.literal q d r c) i) := by
  funext i
  have hi : i.val < scaledPolynomialRecordWidth q + 2 * 2 ^ q := hP.literal q d r c ▸ i.isLt
  unfold passInputs LayerSchedule.carryInputs
  simp only [Fin.val_cast]
  by_cases h1 : i.val < scaledPolynomialRecordWidth q
  · rw [dite_eq_left_of_eq_true (eq_true (show i.val < (bitSource (scaledPolynomialRecordWidth
    q)).width
      from h1))]
    unfold optGate
    rw [ite_eq_left h1]
    exact (stage1_record' h1).trans (selBitSource_read _ h1).symm
  rw [dite_eq_right_of_eq_false (eq_false (show ¬ i.val < (bitSource (scaledPolynomialRecordWidth
    q)).width
      from h1))]
  unfold carryInputs
  by_cases h2' : i.val < scaledPolynomialRecordWidth q + 2 ^ q
  · have hlt : i.val - (bitSource (scaledPolynomialRecordWidth q)).width < 2 ^ q := by
      change i.val - scaledPolynomialRecordWidth q < 2 ^ q
      omega
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    unfold optGate
    rw [ite_eq_right h1, ite_eq_left h2']
    exact stage1_word hC h2 hd hv hn hf hcb (slotOf q o) ⟨_, hlt⟩
  · have hlt : ¬ i.val - (bitSource (scaledPolynomialRecordWidth q)).width < 2 ^ q := by
      change ¬ i.val - scaledPolynomialRecordWidth q < 2 ^ q
      omega
    rw [dite_eq_right_of_eq_false (eq_false hlt)]
    unfold optGate
    have h3 : i.val < scaledPolynomialRecordWidth q + 2 * 2 ^ q := hi
    rw [ite_eq_right h1, ite_eq_right h2', ite_eq_left h3]
    rw [modularBit_natCast_lt (Nat.mod_lt _ (Nat.two_pow_pos q))]
    change _ = (o.val % 2 ^ q).testBit (i.val - scaledPolynomialRecordWidth q - 2 ^ q)
    rfl

/-- The negated flag of option `o`. -/
theorem arm_flag (o : Fin (2 ^ selOptBits q)) :
    (optArm (pass q d r c)).contents
        (fun i => (optGate q d (cand q d r c).width o.val i.val).eval
          ((selStage1 cand q d r c).contents (scaledPolynomialRecordBits rec)
            (selStage1 cand q d r c).depth))
        (optArm (pass q d r c)).depth 0 =
      !((pass q d r c).contents
          (fun i => passInputs rec ((slots q P r c (slotOf q o)).getD 0) (o.val % 2 ^ q)
            (Fin.cast (hP.literal q d r c) i)) (pass q d r c).depth 0 &&
        (slots q P r c (slotOf q o)).isSome && decide (o.val % 2 ^ q < 2 * d + 1)) := by
  have hw : 0 < (pass q d r c).width :=
    (Nat.lt_of_lt_of_le (by unfold neffSelectionWidth; omega) (hP.result q d r c)).trans_le
      (pass q d r c).resultCount_le
  rw [optArm_flag _ _ hw]
  have e0 := arm_passInputs hC hP h2 hd hv hn hf hcb o
  have e1 : (optGate q d (cand q d r c).width o.val (pass q d r c).literalCount).eval
      ((selStage1 cand q d r c).contents (scaledPolynomialRecordBits rec)
        (selStage1 cand q d r c).depth) = (slots q P r c (slotOf q o)).isSome := by
    rw [hP.literal q d r c]
    unfold optGate
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]
    have := stage1_valid hC h2 hd hv hn hf hcb (slotOf q o)
    exact this
  have e2 : (optGate q d (cand q d r c).width o.val ((pass q d r c).literalCount + 1)).eval
      ((selStage1 cand q d r c).contents (scaledPolynomialRecordBits rec)
        (selStage1 cand q d r c).depth) = decide (o.val % 2 ^ q < 2 * d + 1) := by
    rw [hP.literal q d r c]
    unfold optGate
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]
    rfl
  change (!((pass q d r c).contents (fun i => (optGate q d (cand q d r c).width o.val i.val).eval
      ((selStage1 cand q d r c).contents (scaledPolynomialRecordBits rec)
        (selStage1 cand q d r c).depth)) (pass q d r c).depth 0 &&
    (optGate q d (cand q d r c).width o.val (pass q d r c).literalCount).eval
      ((selStage1 cand q d r c).contents (scaledPolynomialRecordBits rec)
        (selStage1 cand q d r c).depth) &&
    (optGate q d (cand q d r c).width o.val ((pass q d r c).literalCount + 1)).eval
      ((selStage1 cand q d r c).contents (scaledPolynomialRecordBits rec)
        (selStage1 cand q d r c).depth))) = _
  rw [e0, e1, e2]

/-- The pass block bits of option `o`. -/
theorem arm_out (o : Fin (2 ^ selOptBits q)) {j : ℕ} (hj : j < (pass q d r c).width) :
    (optArm (pass q d r c)).contents
        (fun i => (optGate q d (cand q d r c).width o.val i.val).eval
          ((selStage1 cand q d r c).contents (scaledPolynomialRecordBits rec)
            (selStage1 cand q d r c).depth))
        (optArm (pass q d r c)).depth (4 + j) =
      (pass q d r c).contents
          (fun i => passInputs rec ((slots q P r c (slotOf q o)).getD 0) (o.val % 2 ^ q)
            (Fin.cast (hP.literal q d r c) i)) (pass q d r c).depth j := by
  rw [optArm_out _ _ hj]
  exact congrArg (fun f => (pass q d r c).contents f (pass q d r c).depth j)
    (arm_passInputs hC hP h2 hd hv hn hf hcb o)

end

end RelativizedClasses
