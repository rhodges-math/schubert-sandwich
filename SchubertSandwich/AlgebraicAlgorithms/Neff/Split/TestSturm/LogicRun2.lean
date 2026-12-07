import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSturm.LogicRun1

/-! # Tests layer: Boolean part of a Sturm arm, stages 4–6 and the output words -/

namespace RelativizedClasses

open Complexity PolynomialSystems
open scoped BigOperators

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

section Stages

variable (D : SturmArmData) (q a b : ℕ)

private theorem wordSum_width_pos : 0 < (wordSumSchedule q).width := by
  have : (wordSumSchedule q).resultCount = 2 ^ q := rfl
  have := (wordSumSchedule q).resultCount_le
  have := Nat.two_pow_pos q
  omega

private theorem wordSum_width_ge : 2 ^ q ≤ (wordSumSchedule q).width := by
  have : (wordSumSchedule q).resultCount = 2 ^ q := rfl
  exact this ▸ (wordSumSchedule q).resultCount_le

/-- The prefix-count stage has room for its retained input registers. -/
theorem sturmLogic3_width_ge : sturmOff3 q + (sturmLogic2 q a b).width ≤ (sturmLogic3 q a
    b).width := by
  exact le_max_right _ _

/-- The compact input record is still present after the prefix-count stage. -/
theorem sturmLogic3_record {p : ℕ} (hp : p < sturmArmLiterals q) :
    (sturmLogic3 q a b).contents (sturmArmRecordBits D q) (sturmLogic3 q a b).depth
      (sturmRec3 q + p) =
      D.read q p := by
  have h1 := sturmLogic1_width_ge q a b
  have h2 := sturmLogic2_width_ge q a b
  have e : sturmRec3 q + p = sturmOff3 q + (sturmOff2 q + (sturmOff1 q + p)) := by
    simp only [sturmRec3]; omega
  rw [e, sturmLogic3_kept D q a b (by omega), sturmLogic2_record D q a b hp]

/-! ## Stage 4: sign parities -/

/-- The positivity-sum stage retains all prefix-count stage registers. -/
theorem sturmLogic4_kept {k : ℕ} (hk : k < (sturmLogic3 q a b).width) :
    (sturmLogic4 q a b).contents (sturmArmRecordBits D q) (sturmLogic4 q a b).depth
      (sturmOff4 q + k) =
      (sturmLogic3 q a b).contents (sturmArmRecordBits D q) (sturmLogic3 q a b).depth k :=
  LayerSchedule.extendWith_kept _ _ _ _ hk

/-- The positivity-sum stage has room for both its new words and its retained registers. -/
theorem sturmLogic4_width_ge : sturmOff4 q + (sturmLogic3 q a b).width ≤ (sturmLogic4 q a
    b).width := by
  exact le_max_right _ _

private theorem modularBit_natOne (i : Fin (2 ^ q)) :
    modularBit (((1 : ℕ) : ℕ) : Word q) i = decide (i.val = 0) := by
  rw [Nat.cast_one]; exact modularBit_one i

private theorem modularBit_natZero (i : Fin (2 ^ q)) :
    modularBit (((0 : ℕ) : ℕ) : Word q) i = false := by
  simp [modularBit]

/-- The fourth stage computes the positivity parity for the addressed row and endpoint. -/
theorem sturmLogic4_run (hq : 0 < q) (hab : a + b ≤ 2 ^ q) {t j : ℕ} (ht : t < 2) (hj : j < 2 ^ q) :
    (sturmLogic4 q a b).contents (sturmArmRecordBits D q) (sturmLogic4 q a b).depth
      ((t * 2 ^ q + j) * (wordSumSchedule q).width) = D.posParity q a b t j := by
  let S := wordSumSchedule q
  let o3 := (sturmLogic3 q a b).contents (sturmArmRecordBits D q) (sturmLogic3 q a b).depth
  have hSw := wordSum_width_ge q
  let blk : Fin (2 * 2 ^ q) := ⟨t * 2 ^ q + j, by
    have : t * 2 ^ q + j < (t + 1) * 2 ^ q := by rw [Nat.add_mul, one_mul]; omega
    have h2 : (t + 1) * 2 ^ q ≤ 2 * 2 ^ q := Nat.mul_le_mul_right _ (by omega)
    omega⟩
  have hdiv : blk.val / 2 ^ q = t := by
    show (t * 2 ^ q + j) / 2 ^ q = t
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos q), Nat.div_eq_of_lt hj, zero_add]
  have hmod : blk.val % 2 ^ q = j := by
    show (t * 2 ^ q + j) % 2 ^ q = j
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  let z : Fin S.width := ⟨0, lt_of_lt_of_le (Nat.two_pow_pos q) hSw⟩
  have hk : blk.val * S.width + z.val < (S.replicate (2 * 2 ^ q)).width := block_address_lt blk z
  have e : (t * 2 ^ q + j) * S.width = blk.val * S.width + z.val := rfl
  rw [e, LayerSchedule.extendWith_core _ _ _ _ hk]
  rw [replicate_blockRoute S (fun blk => wordSumRoute q (sturmPosTermGate q a b blk)) o3 blk z]
  let values : ℕ → Word q := fun s => ((D.posValue q a b t j s : ℕ) : Word q)
  have hrec (p : ℕ) (hp : p < sturmArmLiterals q) : o3 (sturmRec3 q + p) = D.read q p :=
    sturmLogic3_record D q a b hp
  have hlit (c : ℕ) (hc : c < 5) : sturmPosZP q 0 + c < sturmArmLiterals q := by
    simp only [sturmPosZP, sturmArmLiterals]; omega
  have hg : ∀ s bit : Fin (2 ^ q),
      (sturmPosTermGate q a b blk.val s.val bit.val).eval o3 = modularBit (values s.val) bit := by
    intro s bit
    simp only [values]
    unfold sturmPosTermGate SturmArmData.posValue
    rw [hmod, hdiv]
    by_cases hja : j = a
    · rw [ite_eq_left hja, ite_eq_left hja]
      by_cases h0 : s.val = 0
      · rw [ite_eq_left h0]
        by_cases hb : bit.val = 0
        · rw [ite_eq_left ⟨h0, hb⟩, AddressedGate.eval, modularBit_boolWord,
            hrec _ (by have := hlit (2 + t) (by omega); simpa [sturmPosTP] using this),
              D.read_tP ht,
            decide_eq_true hb, Bool.and_true]
        · rw [ite_eq_right (fun h => hb h.2), ite_eq_right (fun h => hb h.2), modularBit_boolWord,
            decide_eq_false hb, Bool.and_false, AddressedGate.eval]
      · rw [ite_eq_right h0, ite_eq_right (fun h => h0 h.1)]
        by_cases h1 : s.val = 1
        · rw [ite_eq_left h1, modularBit_natOne]
          by_cases hb : bit.val = 0
          · rw [ite_eq_left ⟨h1, hb⟩, AddressedGate.eval, decide_eq_true hb]
          · rw [ite_eq_right (fun h => hb h.2), AddressedGate.eval, decide_eq_false hb]
        · rw [ite_eq_right h1, ite_eq_right (fun h => h1 h.1), modularBit_natZero,
          AddressedGate.eval]
    · rw [ite_eq_right hja, ite_eq_right hja]
      by_cases h0 : s.val = 0
      · rw [ite_eq_left h0, ite_eq_left h0, AddressedGate.eval]
        have := sturmLogic3_run D q a b hq hab (i := 2 ^ q - 1 - j) (by omega) bit.isLt
        exact this
      · rw [ite_eq_right h0, ite_eq_right h0]
        by_cases hb : bit.val = 0
        · rw [ite_eq_left hb]
          by_cases h1 : s.val = 1
          · rw [ite_eq_left h1, ite_eq_left h1, modularBit_boolWord, decide_eq_true hb,
            Bool.and_true]
            exact sturmStepGate_eval D q a b hq hab hj (sturmOff3 q) o3
              (fun k hk => sturmLogic3_kept D q a b hk)
          · rw [ite_eq_right h1, ite_eq_right h1]
            by_cases h2 : s.val = 2
            · rw [ite_eq_left h2, ite_eq_left h2, modularBit_boolWord, decide_eq_true hb,
              Bool.and_true,
                AddressedGate.eval, hrec _ (by
                  have := hlit 4 (by omega)
                  simp [sturmPosLC] at this ⊢),
                D.read_lc]
            · rw [ite_eq_right h2, ite_eq_right h2]
              by_cases h3 : s.val = 3
              · rw [ite_eq_left h3, ite_eq_left h3, modularBit_boolWord, decide_eq_true hb,
                Bool.and_true,
                  AddressedGate.eval, hrec _ (sturmArm_row_lt q hj (by show 1 < 2 ^ q + 6; omega)),
                  D.read_tD hj]
              · rw [ite_eq_right h3, ite_eq_right h3]
                by_cases h4 : s.val = 4
                · rw [ite_eq_left h4, ite_eq_left h4, modularBit_boolWord, decide_eq_true hb,
                  Bool.and_true,
                    AddressedGate.eval,
                    hrec _ (sturmArm_row_lt q hj (by show 4 + t < 2 ^ q + 6; omega)),
                      D.read_tN ht hj]
                · rw [ite_eq_right h4, ite_eq_right h4]
                  by_cases h5 : s.val = 5
                  · rw [ite_eq_left h5, ite_eq_left h5, modularBit_natOne, AddressedGate.eval,
                      decide_eq_true hb]
                  · rw [ite_eq_right h5, ite_eq_right h5, modularBit_natZero, AddressedGate.eval]
        · rw [ite_eq_right hb, AddressedGate.eval]
          by_cases h1 : s.val = 1
          · rw [ite_eq_left h1, modularBit_boolWord, decide_eq_false hb, Bool.and_false]
          · rw [ite_eq_right h1]
            by_cases h2 : s.val = 2
            · rw [ite_eq_left h2, modularBit_boolWord, decide_eq_false hb, Bool.and_false]
            · rw [ite_eq_right h2]
              by_cases h3 : s.val = 3
              · rw [ite_eq_left h3, modularBit_boolWord, decide_eq_false hb, Bool.and_false]
              · rw [ite_eq_right h3]
                by_cases h4 : s.val = 4
                · rw [ite_eq_left h4, modularBit_boolWord, decide_eq_false hb, Bool.and_false]
                · rw [ite_eq_right h4]
                  by_cases h5 : s.val = 5
                  · rw [ite_eq_left h5, modularBit_natOne, decide_eq_false hb]
                  · rw [ite_eq_right h5, modularBit_natZero]
  rw [wordSum_routed (sturmPosTermGate q a b blk.val) o3 values hg ⟨0, Nat.two_pow_pos q⟩]
  simp only [values]
  rw [← Nat.cast_sum, modularBit_natCast_zero]
  rfl

/-! ## Stage 5: presence bits -/

/-- The compact input is preserved after the positivity-sum stage. -/
theorem sturmLogic4_record {p : ℕ} (hp : p < sturmArmLiterals q) :
    (sturmLogic4 q a b).contents (sturmArmRecordBits D q) (sturmLogic4 q a b).depth
      (sturmRec4 q + p) =
      D.read q p := by
  have h1 := sturmLogic1_width_ge q a b
  have h2 := sturmLogic2_width_ge q a b
  have h3 := sturmLogic3_width_ge q a b
  have e : sturmRec4 q + p = sturmOff4 q + (sturmRec3 q + p) := by
    simp only [sturmRec4]; omega
  rw [e, sturmLogic4_kept D q a b (by simp only [sturmRec3] at *; omega), sturmLogic3_record
    D q a b hp]

/-- The presence stage keeps all preceding registers after its flags. -/
theorem sturmLogic5_kept {k : ℕ} (hk : k < (sturmLogic4 q a b).width) :
    (sturmLogic5 q a b).contents (sturmArmRecordBits D q) (sturmLogic5 q a b).depth
      (2 * 2 ^ q + k) =
      (sturmLogic4 q a b).contents (sturmArmRecordBits D q) (sturmLogic4 q a b).depth k :=
  LayerSchedule.extendWith_kept _ _ _ _ hk

/-- The first output block of the presence stage records the nonzero rows at both endpoints. -/
theorem sturmLogic5_run {t j : ℕ} (ht : t < 2) (hj : j < 2 ^ q) :
    (sturmLogic5 q a b).contents (sturmArmRecordBits D q) (sturmLogic5 q a b).depth
      (t * 2 ^ q + j) =
      D.present a b t j := by
  let o4 := (sturmLogic4 q a b).contents (sturmArmRecordBits D q) (sturmLogic4 q a b).depth
  have hk : t * 2 ^ q + j < (bitSource (2 * 2 ^ q)).width := by
    show t * 2 ^ q + j < 2 * 2 ^ q
    have : t * 2 ^ q + j < (t + 1) * 2 ^ q := by rw [Nat.add_mul, one_mul]; omega
    have h2 : (t + 1) * 2 ^ q ≤ 2 * 2 ^ q := Nat.mul_le_mul_right _ (by omega)
    omega
  rw [LayerSchedule.extendWith_core _ _ _ _ hk]
  rw [bitSource_contents _ ⟨_, hk⟩]
  have hdiv : (t * 2 ^ q + j) / 2 ^ q = t := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos q), Nat.div_eq_of_lt hj, zero_add]
  have hmod : (t * 2 ^ q + j) % 2 ^ q = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have hrec (p : ℕ) (hp : p < sturmArmLiterals q) : o4 (sturmRec4 q + p) = D.read q p :=
    sturmLogic4_record D q a b hp
  show (sturmPresentGate q a b (t * 2 ^ q + j)).eval o4 = _
  unfold sturmPresentGate SturmArmData.present SturmArmData.flag
  rw [hmod, hdiv]
  by_cases hja : j = a
  · rw [ite_eq_left hja, ite_eq_left hja, AddressedGate.eval,
      hrec _ (by simp only [sturmPosZP, sturmArmLiterals]; omega), D.read_zP ht]
  · rw [ite_eq_right hja, ite_eq_right hja]
    by_cases hjb : j ≤ b
    · rw [ite_eq_left hjb, AddressedGate.eval, decide_eq_true hjb, Bool.true_and,
        hrec _ (sturmArm_posZD_lt q hj), D.read_zD hj,
        hrec _ (sturmArm_row_lt q hj (by show 2 + t < 2 ^ q + 6; omega)), D.read_zN ht hj]
    · rw [ite_eq_right hjb, AddressedGate.eval, decide_eq_false hjb, Bool.false_and, Bool.false_and]

/-! ## Stage 6: the two sign variations -/

/-- The complete Boolean circuit gives the modular variation count of the endpoint's sign slots. -/
theorem sturmLogic_run (hq : 0 < q) (hab : a + b ≤ 2 ^ q) {t : ℕ} (ht : t < 2) (bit : Fin (2 ^ q)) :
    (sturmLogic q a b).contents (sturmArmRecordBits D q) (sturmLogic q a b).depth
      (t * (signVariationSchedule q).width + bit.val) =
      modularBit ((signVariation (List.ofFn (D.slot q a b t)) : ℕ) : Word q) bit := by
  let V := signVariationSchedule q
  let o5 := (sturmLogic5 q a b).contents (sturmArmRecordBits D q) (sturmLogic5 q a b).depth
  have hV : 2 ^ q ≤ V.width := by
    have : 2 ^ q ≤ V.resultCount := by
      change 2 ^ q ≤ (encodedProductBank (2 ^ q + 3) q (signSummaryAppendSchedule q)
        rfl).resultCount
      exact Nat.le_add_right _ _
    exact this.trans V.resultCount_le
  rw [LayerSchedule.routeInto_contents]
  let tt : Fin 2 := ⟨t, ht⟩
  let bb : Fin V.width := ⟨bit.val, by omega⟩
  change (V.replicate 2).contents _ (V.replicate 2).depth (tt.val * V.width + bb.val) = _
  rw [replicate_blockRoute V (sturmSignGate q) o5 tt bb]
  have h4 := sturmLogic4_width_ge q a b
  have hw := wordSum_width_pos q
  have hinputs : (fun i : Fin V.literalCount => (sturmSignGate q t i.val).eval o5) =
      signVariationInputs (D.slot q a b t) := by
    funext w
    unfold signVariationInputs carryInputs sturmSignGate SturmArmData.slot
    by_cases hw' : w.val < 2 ^ q
    · rw [dite_eq_left hw', ite_eq_left hw', AddressedGate.eval]
      have h5 : o5 (t * 2 ^ q + (2 ^ q - 1 - w.val)) = D.present a b t (2 ^ q - 1 - w.val) :=
        sturmLogic5_run D q a b ht (by omega)
      rw [h5]
      beta_reduce
      cases h : D.present a b t (2 ^ q - 1 - w.val) <;> simp
    · rw [dite_eq_right hw', ite_eq_right hw', AddressedGate.eval]
      have hwl : w.val < 2 * 2 ^ q := w.isLt
      have hjn : 2 ^ q - 1 - (w.val - 2 ^ q) < 2 ^ q := by omega
      have h5 : o5 (t * 2 ^ q + (2 ^ q - 1 - (w.val - 2 ^ q))) =
          D.present a b t (2 ^ q - 1 - (w.val - 2 ^ q)) := sturmLogic5_run D q a b ht hjn
      rw [h5]
      have hpos : (t * 2 ^ q + (2 ^ q - 1 - (w.val - 2 ^ q))) * (wordSumSchedule q).width <
          (sturmLogic4 q a b).width := by
        have hlt : t * 2 ^ q + (2 ^ q - 1 - (w.val - 2 ^ q)) < 2 * 2 ^ q := by
          have : t * 2 ^ q + (2 ^ q - 1 - (w.val - 2 ^ q)) < (t + 1) * 2 ^ q := by
            rw [Nat.add_mul, one_mul]; omega
          have h2 : (t + 1) * 2 ^ q ≤ 2 * 2 ^ q := Nat.mul_le_mul_right _ (by omega)
          omega
        have : (t * 2 ^ q + (2 ^ q - 1 - (w.val - 2 ^ q))) * (wordSumSchedule q).width <
          sturmOff4 q :=
          Nat.mul_lt_mul_of_pos_right hlt hw
        omega
      have h6 : o5 (2 * 2 ^ q + (t * 2 ^ q + (2 ^ q - 1 - (w.val - 2 ^ q))) * (wordSumSchedule
        q).width) =
          D.posParity q a b t (2 ^ q - 1 - (w.val - 2 ^ q)) :=
        (sturmLogic5_kept D q a b hpos).trans (sturmLogic4_run D q a b hq hab ht hjn)
      rw [h6]
      beta_reduce
      cases h : D.present a b t (2 ^ q - 1 - (w.val - 2 ^ q)) <;> simp
  have hev := V.eval_eq_contents (signVariationInputs (D.slot q a b t)) (bit.castLE
    (Nat.le_add_right _ _))
  change _ = V.contents _ V.depth bit.val at hev
  change V.contents (fun i => (sturmSignGate q t i.val).eval o5) V.depth bit.val = _
  rw [hinputs, ← hev, signVariationSchedule_eval]

end Stages

end RelativizedClasses
