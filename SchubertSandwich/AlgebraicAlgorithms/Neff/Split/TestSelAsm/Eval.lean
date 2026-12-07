import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSelAsm.Arm

/-! # Tests selection, assembly: correctness of the selection schedule -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial
open scoped Polynomial

/-- The split of option slot `o` (center of its candidate slot, band `o mod 2 ^ q`). -/
noncomputable def splitOf (slots : (q : ℕ) → ℚ[X] → ℕ → ℕ → Fin (2 ^ candSlotBits q) → Option ℤ)
    (q : ℕ) (P : ℚ[X]) (r c : ℕ) (o : Fin (2 ^ selOptBits q)) : RationalNeffSplit :=
  ⟨(((slots q P r c (slotOf q o)).getD 0 : ℤ) : ℚ) / 2 ^ c, o.val % 2 ^ q⟩

/-- The option flags: the option is valid and passes. -/
noncomputable def selFlags (slots : (q : ℕ) → ℚ[X] → ℕ → ℕ → Fin (2 ^ candSlotBits q) → Option ℤ)
    (B : NeffPanelBudget) (q d : ℕ) (P : ℚ[X]) (r c : ℕ) (o : Fin (2 ^ selOptBits q)) : Bool :=
  optionalSlotPass (rationalNeffSplitPass P B.cap B.clearance B.contourRadius)
    (optionChoices q c d (slots q P r c) o)

/-- A passing flag identifies an occupied candidate slot and a band within the allowed range. -/
theorem selFlags_true {slots : (q : ℕ) → ℚ[X] → ℕ → ℕ → Fin (2 ^ candSlotBits q) → Option ℤ}
    {B : NeffPanelBudget} {q d : ℕ} {P : ℚ[X]} {r c : ℕ} {o : Fin (2 ^ selOptBits q)}
    (h : selFlags slots B q d P r c o = true) :
    ∃ m, slots q P r c (slotOf q o) = some m ∧ o.val % 2 ^ q < 2 * d + 1 ∧
      optionChoices q c d (slots q P r c) o = some (splitOf slots q P r c o) := by
  unfold selFlags at h
  rw [optionChoices_eq] at h ⊢
  by_cases hb : o.val % 2 ^ q < 2 * d + 1
  · rw [ite_eq_left hb] at h ⊢
    cases hs : slots q P r c (slotOf q o) with
    | none => rw [hs] at h; exact absurd h (by simp [optionalSlotPass])
    | some m => exact ⟨m, rfl, hb, by simp [splitOf, hs]⟩
  · rw [ite_eq_right hb] at h
    exact absurd h (by simp [optionalSlotPass])

/-- The option arm reserves four flag registers in addition to the pass schedule width. -/
theorem optArm_width_ge (P : LayerSchedule) : 4 + P.width ≤ (optArm P).width := by
  rw [LayerSchedule.extendWith_width, LayerSchedule.extendWith_width]
  change 4 + P.width ≤ max (max _ (P.width + _)) (4 + max _ (P.width + _))
  omega

section

variable {cand pass : ℕ → ℕ → ℕ → ℕ → LayerSchedule}
  {slots : (q : ℕ) → ℚ[X] → ℕ → ℕ → Fin (2 ^ candSlotBits q) → Option ℤ}
  {cbits pbits : ℕ → ℕ → ℕ → ℕ → ℕ}
  (hC : CandGadget cand slots cbits) (hP : PassGadget pass pbits)
  {q d r c w : ℕ} {b : NeffRecursionBudget} {rec : GaussianScaledPolynomial} {P : ℚ[X]}
  (hr : b.radiusBits = r) (hc : b.clearanceBits = c)
  (h2 : 2 ≤ d) (hd : P.natDegree = d) (hv : rec.value = P.map (algebraMap ℚ GaussianRational))
  (hn : rec.numerator.natDegree ≤ d) (hf : rec.FitsPrefix (d + 1) w) (hcb : cbits d r c w < 2 ^ q)
  (hpb : pbits d r c w < 2 ^ q)

include hC hP hr hc h2 hd hv hn hf hcb hpb

omit hP hr hc h2 hd hv hn hf hcb hpb in
/-- Every encoded candidate integer, including the default zero, fits the center bound. -/
theorem slot_bound (o : Fin (2 ^ selOptBits q)) :
    |((slots q P r c (slotOf q o)).getD 0 : ℤ)| ≤ 2 ^ (r + c + 4) := by
  cases hs : slots q P r c (slotOf q o) with
  | none => simp
  | some m => exact hC.bound q P r c _ m hs

omit hcb in
/-- The pass block reads, for a band in range, the selection record. -/
theorem pass_bits (o : Fin (2 ^ selOptBits q)) (hb : o.val % 2 ^ q < 2 * d + 1)
    (j : Fin (neffSelectionWidth q)) :
    (pass q d r c).contents
        (fun i => passInputs rec ((slots q P r c (slotOf q o)).getD 0) (o.val % 2 ^ q)
          (Fin.cast (hP.literal q d r c) i)) (pass q d r c).depth j.val =
      if j.val = 0 then rationalNeffSplitPass P (b.atDegree d).cap (b.atDegree d).clearance
          (b.atDegree d).contourRadius (splitOf slots q P r c o)
      else neffSelectionBit (b.atDegree d) P
        (some (centerFraction c ((slots q P r c (slotOf q o)).getD 0), splitOf slots q P r
          c o)) j :=
  hP.eval q d r c w b rec P _ _ hr hc h2 hd hv hn hf hpb
    (slot_bound hC o) hb j

omit hcb in
/-- The arm flag (negated twice) is the option flag. -/
private theorem flag_eq (o : Fin (2 ^ selOptBits q)) :
    ((pass q d r c).contents
          (fun i => passInputs rec ((slots q P r c (slotOf q o)).getD 0) (o.val % 2 ^ q)
            (Fin.cast (hP.literal q d r c) i)) (pass q d r c).depth 0 &&
        (slots q P r c (slotOf q o)).isSome && decide (o.val % 2 ^ q < 2 * d + 1)) =
      selFlags slots (b.atDegree d) q d P r c o := by
  unfold selFlags
  rw [optionChoices_eq]
  by_cases hb : o.val % 2 ^ q < 2 * d + 1
  · rw [ite_eq_left hb, decide_eq_true hb, Bool.and_true]
    have h0 := pass_bits hC hP hr hc h2 hd hv hn hf hpb o hb ⟨0, by
      unfold neffSelectionWidth; omega⟩
    rw [ite_eq_left (rfl : (0 : ℕ) = 0)] at h0
    rw [h0]
    cases hs : slots q P r c (slotOf q o) with
    | none => simp [optionalSlotPass]
    | some m => simp [optionalSlotPass, splitOf, hs]
  · rw [ite_eq_right hb, decide_eq_false hb, Bool.and_false]
    rfl

/-- The routed input of the final selection. -/
theorem final_inputs :
    (fun k : Fin (firstSlotSelect (selOptBits q) (selRecordWidth q)).literalCount =>
      (selFinalRoute q (optArm (pass q d r c)).width k.val).eval
        ((selStage2 cand pass q d r c).contents (scaledPolynomialRecordBits rec)
          (selStage2 cand pass q d r c).depth)) =
      firstSlotInputs (selFlags slots (b.atDegree d) q d P r c)
        (fun o bb => (pass q d r c).contents
          (fun i => passInputs rec ((slots q P r c (slotOf q o)).getD 0) (o.val % 2 ^ q)
            (Fin.cast (hP.literal q d r c) i)) (pass q d r c).depth (1 + bb.val)) := by
  funext k
  have hk : k.val < 2 ^ selOptBits q + 2 ^ selOptBits q * selRecordWidth q := k.isLt
  unfold firstSlotInputs LayerSchedule.carryInputs selFinalRoute
  by_cases h1 : k.val < 2 ^ selOptBits q
  · rw [ite_eq_left h1, dite_eq_left_of_eq_true (eq_true (show k.val < (bitSource (2 ^
    selOptBits q)).width
      from h1))]
    have ha := selStage2_arm cand pass q d r c (scaledPolynomialRecordBits rec) ⟨k.val, h1⟩
      (j := 0) (by have := optArm_width_ge (pass q d r c); omega)
    rw [Nat.add_zero] at ha
    change (!_) = _
    rw [ha, arm_flag hC hP h2 hd hv hn hf hcb ⟨k.val, h1⟩,
      flag_eq hC hP hr hc h2 hd hv hn hf hpb ⟨k.val, h1⟩, Bool.not_not]
    exact (selBitSource_read _ h1).symm
  · rw [ite_eq_right h1, dite_eq_right_of_eq_false (eq_false (show ¬ k.val < (bitSource
    (2 ^ selOptBits q)).width
      from h1))]
    have hw : 0 < selRecordWidth q := by unfold selRecordWidth; positivity
    have ho : (k.val - 2 ^ selOptBits q) / selRecordWidth q < 2 ^ selOptBits q := by
      rw [Nat.div_lt_iff_lt_mul hw]
      have := Nat.mul_comm (2 ^ selOptBits q) (selRecordWidth q)
      omega
    have hbb := Nat.mod_lt (k.val - 2 ^ selOptBits q) hw
    have hpw : 1 + (k.val - 2 ^ selOptBits q) % selRecordWidth q < (pass q d r c).width := by
      have e1 : neffSelectionWidth q ≤ (pass q d r c).resultCount := hP.result q d r c
      have e2 := (pass q d r c).resultCount_le
      have e3 : neffSelectionWidth q = 1 + selRecordWidth q := by
        unfold neffSelectionWidth selRecordWidth; ring
      omega
    have ha := selStage2_arm cand pass q d r c (scaledPolynomialRecordBits rec) ⟨_, ho⟩
      (j := 4 + (1 + (k.val - 2 ^ selOptBits q) % selRecordWidth q))
      (by have := optArm_width_ge (pass q d r c); omega)
    change _ = (bitSource (selRecordWidth q)).packBlocks _ ⟨k.val - (bitSource (2 ^ selOptBits
      q)).width, _⟩
    unfold LayerSchedule.packBlocks
    rw [dite_eq_left_of_eq_true (eq_true hbb)]
    have e : (AddressedGate.copy ((k.val - 2 ^ selOptBits q) / selRecordWidth q *
        (optArm (pass q d r c)).width + 4 + (1 + (k.val - 2 ^ selOptBits q) % selRecordWidth
          q))).eval
          ((selStage2 cand pass q d r c).contents (scaledPolynomialRecordBits rec)
            (selStage2 cand pass q d r c).depth) =
        (selStage2 cand pass q d r c).contents (scaledPolynomialRecordBits rec)
          (selStage2 cand pass q d r c).depth
          ((⟨_, ho⟩ : Fin (2 ^ selOptBits q)).val * (optArm (pass q d r c)).width +
            (4 + (1 + (k.val - 2 ^ selOptBits q) % selRecordWidth q))) := by
      change (selStage2 cand pass q d r c).contents (scaledPolynomialRecordBits rec)
        (selStage2 cand pass q d r c).depth _ = _
      congr 1
      change _ = (k.val - 2 ^ selOptBits q) / selRecordWidth q * (optArm (pass q d r c)).width + _
      omega
    rw [e, ha, arm_out hC hP h2 hd hv hn hf hcb _ hpw]

end

end RelativizedClasses
