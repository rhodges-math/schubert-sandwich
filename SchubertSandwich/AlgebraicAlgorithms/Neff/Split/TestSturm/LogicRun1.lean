import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.TestSturm.LogicDefs

/-! # Tests layer: Boolean part of a Sturm arm, stages 1–3 -/

namespace RelativizedClasses

open Complexity
open scoped BigOperators

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The retained source and extension widths fit within the combined schedule width. -/
theorem LayerSchedule.extendWith_width_ge (s t : LayerSchedule) (route : ℕ → AddressedGate) :
    t.width + s.width ≤ (s.extendWith t route).width := le_max_right _ _

namespace SturmArmData

variable (D : SturmArmData) {q : ℕ}

/-- A compact row read selects its determinant and numerator flags or an addressed cofactor bit. -/
theorem read_row {j c : ℕ} (hj : j < 2 ^ q) (hc : c < sturmRowLen q) :
    D.read q (j * sturmRowLen q + c) =
      if c = 0 then D.zD j else if c = 1 then D.tD j else if c = 2 then D.zN 0 j
      else if c = 3 then D.zN 1 j else if c = 4 then D.tN 0 j else if c = 5 then D.tN 1 j
      else D.tC j (c - 6) := by
  have hR : 0 < sturmRowLen q := by positivity
  have hlt : j * sturmRowLen q + c < 2 ^ q * sturmRowLen q := by
    calc j * sturmRowLen q + c < j * sturmRowLen q + sturmRowLen q := by omega
      _ = (j + 1) * sturmRowLen q := by ring
      _ ≤ 2 ^ q * sturmRowLen q := Nat.mul_le_mul_right _ hj
  have hdiv : (j * sturmRowLen q + c) / sturmRowLen q = j := by
    rw [Nat.mul_comm, Nat.mul_add_div hR, Nat.div_eq_of_lt hc, add_zero]
  have hmod : (j * sturmRowLen q + c) % sturmRowLen q = c := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  unfold read
  simp only [hlt, ↓reduceIte, hdiv, hmod]

/-- The head fields read the two endpoint flag pairs and the leading sign. -/
theorem read_head (c : ℕ) :
    D.read q (2 ^ q * sturmRowLen q + c) =
      if c = 0 then D.zP 0 else if c = 1 then D.zP 1 else if c = 2 then D.tP 0
      else if c = 3 then D.tP 1 else D.lc := by
  have h1 : ¬ 2 ^ q * sturmRowLen q + c < 2 ^ q * sturmRowLen q := by omega
  unfold read
  simp only [h1, ↓reduceIte, Nat.add_sub_cancel_left]

/-- The determinant nonzero address reads the nonzero flag of the selected row. -/
theorem read_zD {j : ℕ} (hj : j < 2 ^ q) : D.read q (sturmPosZD q j) = D.zD j := by
  have := D.read_row hj (c := 0) (by positivity)
  simpa using this

/-- The determinant sign address reads the negative flag of the selected row. -/
theorem read_tD {j : ℕ} (hj : j < 2 ^ q) : D.read q (sturmPosTD q j) = D.tD j := by
  have := D.read_row hj (c := 1) (by simp)
  simpa using this

/-- The numerator nonzero address reads the flag of the selected row at the selected endpoint. -/
theorem read_zN {t j : ℕ} (ht : t < 2) (hj : j < 2 ^ q) : D.read q (sturmPosZN q t j)
    = D.zN t j := by
  have := D.read_row hj (c := 2 + t) (by show _ < 2 ^ q + 6; omega)
  interval_cases t <;> simpa using this

/-- The numerator sign address reads the negative flag of the selected row at the selected
endpoint. -/
theorem read_tN {t j : ℕ} (ht : t < 2) (hj : j < 2 ^ q) : D.read q (sturmPosTN q t j)
    = D.tN t j := by
  have := D.read_row hj (c := 4 + t) (by show _ < 2 ^ q + 6; omega)
  interval_cases t <;> simpa using this

/-- The cofactor address reads the specified negative cofactor flag. -/
theorem read_tC {j k : ℕ} (hj : j < 2 ^ q) (hk : k < 2 ^ q) : D.read q (sturmPosTC q j k)
    = D.tC j k := by
  have := D.read_row hj (c := 6 + k) (by show _ < 2 ^ q + 6; omega)
  rw [this]
  have h0 : 6 + k ≠ 0 := by omega
  have h1 : 6 + k ≠ 1 := by omega
  have h2 : 6 + k ≠ 2 := by omega
  have h3 : 6 + k ≠ 3 := by omega
  have h4 : 6 + k ≠ 4 := by omega
  have h5 : 6 + k ≠ 5 := by omega
  simp only [h0, h1, h2, h3, h4, h5, ↓reduceIte, Nat.add_sub_cancel_left]

/-- The head nonzero address reads the nonzero flag at the selected endpoint. -/
theorem read_zP {t : ℕ} (ht : t < 2) : D.read q (sturmPosZP q t) = D.zP t := by
  have := D.read_head (q := q) t
  interval_cases t <;> simpa using this

/-- The head sign address reads the negative flag at the selected endpoint. -/
theorem read_tP {t : ℕ} (ht : t < 2) : D.read q (sturmPosTP q t) = D.tP t := by
  have := D.read_head (q := q) (2 + t)
  interval_cases t <;> simpa using this

/-- Reading the leading coefficient sign address gives the stored leading sign. -/
theorem read_lc : D.read q (sturmPosLC q) = D.lc := by
  have := D.read_head (q := q) 4
  simpa using this

end SturmArmData

/-! ## Stage 1: first masked degree above each slot -/

section Stages

variable (D : SturmArmData) (q a b : ℕ)

/-- The compact record as an input. -/
abbrev sturmArmRecordBits (D : SturmArmData) (q : ℕ) : Fin (sturmArmLiterals q) → Bool :=
  fun w => D.read q w.val

private theorem record_lt {p : ℕ} (hp : p < sturmArmLiterals q) : p < (bitSource (sturmArmLiterals
    q)).width := hp

/-- The first logic stage keeps the compact input record after the predecessor flags. -/
theorem sturmLogic1_kept {p : ℕ} (hp : p < sturmArmLiterals q) :
    (sturmLogic1 q a b).contents (sturmArmRecordBits D q) (sturmLogic1 q a b).depth
      (sturmOff1 q + p) =
      D.read q p := by
  rw [LayerSchedule.extendWith_kept _ _ _ _ (record_lt q hp)]
  exact bitSource_contents (sturmArmRecordBits D q) ⟨p, hp⟩

/-- The determinant nonzero address of a valid row lies within the compact input. -/
theorem sturmArm_posZD_lt {j : ℕ} (hj : j < 2 ^ q) : sturmPosZD q j < sturmArmLiterals q := by
  have : (j + 1) * sturmRowLen q ≤ 2 ^ q * sturmRowLen q := Nat.mul_le_mul_right _ hj
  simp only [sturmPosZD, sturmArmLiterals]; nlinarith

/-- A valid row and local bit give an address within the compact input. -/
theorem sturmArm_row_lt {j c : ℕ} (hj : j < 2 ^ q) (hc : c < sturmRowLen q) :
    j * sturmRowLen q + c < sturmArmLiterals q := by
  have : (j + 1) * sturmRowLen q ≤ 2 ^ q * sturmRowLen q := Nat.mul_le_mul_right _ hj
  simp only [sturmArmLiterals]; nlinarith

/-- The first logic stage selects the next present degree above each row. -/
theorem sturmLogic1_run {j m : ℕ} (hj : j < 2 ^ q) (hm : m < 2 ^ q) :
    (sturmLogic1 q a b).contents (sturmArmRecordBits D q) (sturmLogic1 q a b).depth
      (j * (firstPassingSchedule q).width + m) = D.next a b j m := by
  let F := firstPassingSchedule q
  have hFw : 2 ^ q ≤ F.width := by
    have : F.resultCount = 2 ^ q := rfl
    exact this ▸ F.resultCount_le
  have hk : j * F.width + m < (F.replicate (2 ^ q)).width :=
    block_address_lt (⟨j, hj⟩ : Fin (2 ^ q)) (⟨m, by omega⟩ : Fin F.width)
  rw [LayerSchedule.extendWith_core _ _ _ _ hk]
  rw [replicate_blockRoute F (sturmNextGate q a b)
    ((bitSource (sturmArmLiterals q)).contents (sturmArmRecordBits D q) (bitSource
      (sturmArmLiterals q)).depth)
    (⟨j, hj⟩ : Fin (2 ^ q)) (⟨m, by omega⟩ : Fin F.width)]
  have hgate (i : ℕ) (hi : i < 2 ^ q) :
      (sturmNextGate q a b j i).eval
        ((bitSource (sturmArmLiterals q)).contents (sturmArmRecordBits D q) 0) = D.above a
          b j i := by
    unfold sturmNextGate SturmArmData.above SturmArmData.mask SturmArmData.flag
    by_cases h1 : j < i
    · by_cases h2 : i = a
      · subst h2
        simp [h1, AddressedGate.eval]
      · by_cases h3 : i ≤ b
        · simp only [h1, h2, h3, ↓reduceIte, AddressedGate.eval, decide_true, decide_false,
            Bool.true_and, Bool.false_or]
          rw [bitSource_contents (sturmArmRecordBits D q) ⟨_, sturmArm_posZD_lt q hi⟩]
          exact D.read_zD hi
        · simp [h1, h2, h3, AddressedGate.eval]
    · simp [h1, AddressedGate.eval]
  have hev := F.eval_eq_contents (fun i => (sturmNextGate q a b j i.val).eval
      ((bitSource (sturmArmLiterals q)).contents (sturmArmRecordBits D q) 0)) ⟨m, hm⟩
  change _ = F.contents _ F.depth m at hev
  change F.contents _ F.depth m = _
  rw [← hev, firstPassingSchedule_eval]
  unfold SturmArmData.next
  rw [hgate m hm]
  congr 2
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨m', hlt, hm'⟩
    exact ⟨m'.val, hlt, (hgate m'.val m'.isLt) ▸ hm'⟩
  · rintro ⟨m', hlt, hm'⟩
    exact ⟨⟨m', by omega⟩, hlt, (hgate m' (by omega)).symm ▸ hm'⟩

/-! ## Stage 2: step parities -/

/-- The first logic stage has room for its output bank and the retained compact input. -/
theorem sturmLogic1_width_ge : sturmOff1 q + sturmArmLiterals q ≤ (sturmLogic1 q a b).width := by
  exact le_max_right _ _

/-- The second logic stage retains all first-stage registers after its parity sum results. -/
theorem sturmLogic2_kept {k : ℕ} (hk : k < (sturmLogic1 q a b).width) :
    (sturmLogic2 q a b).contents (sturmArmRecordBits D q) (sturmLogic2 q a b).depth
      (sturmOff2 q + k) =
      (sturmLogic1 q a b).contents (sturmArmRecordBits D q) (sturmLogic1 q a b).depth k :=
  LayerSchedule.extendWith_kept _ _ _ _ hk

/-- The low bit of the second-stage sum is the addressed negative-step parity. -/
theorem sturmLogic2_run (hq : 0 < q) (hab : a + b ≤ 2 ^ q) {j : ℕ} (hj : j < 2 ^ q) :
    (sturmLogic2 q a b).contents (sturmArmRecordBits D q) (sturmLogic2 q a b).depth
      (j * (wordSumSchedule q).width) = D.stepParity q a b j := by
  let S := wordSumSchedule q
  let o1 := (sturmLogic1 q a b).contents (sturmArmRecordBits D q) (sturmLogic1 q a b).depth
  have hSw : 2 ^ q ≤ S.width := by
    have : S.resultCount = 2 ^ q := rfl
    exact this ▸ S.resultCount_le
  let z : Fin S.width := ⟨0, by have := Nat.two_pow_pos q; omega⟩
  have hk : j * S.width + z.val < (S.replicate (2 ^ q)).width :=
    block_address_lt (⟨j, hj⟩ : Fin (2 ^ q)) z
  have e : j * S.width = j * S.width + z.val := rfl
  rw [e, LayerSchedule.extendWith_core _ _ _ _ hk]
  rw [replicate_blockRoute S (fun j => wordSumRoute q (sturmStepTermGate q a b j)) o1
    (⟨j, hj⟩ : Fin (2 ^ q)) z]
  let values : ℕ → Word q := fun s => ((if D.stepTerm q a b j s then 1 else 0 : ℕ) : Word q)
  have hn2 : 2 ≤ 2 ^ q := Nat.pow_le_pow_right (by decide : 0 < 2) hq
  have hK := sturmLogic1_width_ge q a b
  have hrec (p : ℕ) (hp : p < sturmArmLiterals q) : o1 (sturmOff1 q + p) = D.read q p :=
    sturmLogic1_kept D q a b hp
  have hg : ∀ s bit : Fin (2 ^ q),
      (sturmStepTermGate q a b j s.val bit.val).eval o1 = modularBit (values s.val) bit := by
    intro s bit
    simp only [values]
    rw [modularBit_boolWord]
    unfold sturmStepTermGate SturmArmData.stepTerm
    by_cases hb : bit.val = 0
    · rw [ite_eq_left hb, decide_eq_true hb, Bool.and_true]
      by_cases h0 : s.val = 0
      · rw [ite_eq_left h0, ite_eq_left h0, AddressedGate.eval,
          hrec _ (by simp only [sturmPosLC, sturmArmLiterals]; omega), D.read_lc]
      · rw [ite_eq_right h0, ite_eq_right h0]
        by_cases h1 : s.val = 2 ^ q - 1
        · rw [ite_eq_left h1, ite_eq_left h1, AddressedGate.eval,
            hrec _ (sturmArm_row_lt q hj (by show 1 < 2 ^ q + 6; omega)), D.read_tD hj]
        · rw [ite_eq_right h1, ite_eq_right h1]
          by_cases h2 : j < s.val ∧ s.val ≤ a
          · have hkc : (b - j) + (a - s.val) < 2 ^ q := by omega
            have hnx : o1 (j * (firstPassingSchedule q).width + s.val) = D.next a b j s.val :=
              sturmLogic1_run D q a b hj s.isLt
            rw [ite_eq_left h2, AddressedGate.eval, decide_eq_true h2, Bool.true_and, hnx,
              hrec _ (sturmArm_row_lt q hj (by show 6 + _ < 2 ^ q + 6; omega)), D.read_tC hj hkc]
          · rw [ite_eq_right h2, AddressedGate.eval, decide_eq_false h2, Bool.false_and,
            Bool.false_and]
    · rw [ite_eq_right hb, AddressedGate.eval, decide_eq_false hb, Bool.and_false]
  rw [wordSum_routed (sturmStepTermGate q a b j) o1 values hg ⟨0, Nat.two_pow_pos q⟩]
  simp only [values]
  rw [← Nat.cast_sum, modularBit_natCast_zero]
  rfl

/-! ## Stage 3: prefix counts of negative steps -/

/-- The second logic stage has room for the previous registers after its new sum bank. -/
theorem sturmLogic2_width_ge : sturmOff2 q + (sturmLogic1 q a b).width ≤ (sturmLogic2 q a
    b).width := by
  exact le_max_right _ _

/-- The prefix-count stage retains all second-stage registers. -/
theorem sturmLogic3_kept {k : ℕ} (hk : k < (sturmLogic2 q a b).width) :
    (sturmLogic3 q a b).contents (sturmArmRecordBits D q) (sturmLogic3 q a b).depth
      (sturmOff3 q + k) =
      (sturmLogic2 q a b).contents (sturmArmRecordBits D q) (sturmLogic2 q a b).depth k :=
  LayerSchedule.extendWith_kept _ _ _ _ hk

/-- Stage 2 reads of the record. -/
theorem sturmLogic2_record {p : ℕ} (hp : p < sturmArmLiterals q) :
    (sturmLogic2 q a b).contents (sturmArmRecordBits D q) (sturmLogic2 q a b).depth
      (sturmOff2 q + (sturmOff1 q + p)) = D.read q p := by
  have := sturmLogic1_width_ge q a b
  rw [sturmLogic2_kept D q a b (by omega), sturmLogic1_kept D q a b hp]

/-- The step gate evaluates to the step bit. -/
theorem sturmStepGate_eval (hq : 0 < q) (hab : a + b ≤ 2 ^ q) {j : ℕ} (hj : j < 2 ^ q) (offset : ℕ)
    (read : ℕ → Bool)
    (hread : ∀ k < (sturmLogic2 q a b).width, read (offset + k) =
      (sturmLogic2 q a b).contents (sturmArmRecordBits D q) (sturmLogic2 q a b).depth k) :
    (sturmStepGate q b j offset).eval read = D.step q a b j := by
  have h1 := sturmLogic1_width_ge q a b
  have h2 := sturmLogic2_width_ge q a b
  unfold sturmStepGate SturmArmData.step SturmArmData.flag
  by_cases hjb : j ≤ b
  · simp only [hjb, ↓reduceIte, AddressedGate.eval, decide_true, Bool.true_and]
    have hz : sturmPosZD q j < sturmArmLiterals q := sturmArm_posZD_lt q hj
    have hlt : sturmOff2 q + (sturmOff1 q + sturmPosZD q j) < (sturmLogic2 q a b).width :=
      (Nat.add_lt_add_left (Nat.add_lt_add_left hz _) _).trans_le (by omega)
    rw [hread _ hlt, sturmLogic2_record D q a b hz, D.read_zD hj]
    have hw : 0 < (wordSumSchedule q).width := by
      have : (wordSumSchedule q).resultCount = 2 ^ q := rfl
      have := (wordSumSchedule q).resultCount_le
      have := Nat.two_pow_pos q
      omega
    have hjw' : j * (wordSumSchedule q).width < sturmOff2 q :=
      Nat.mul_lt_mul_of_pos_right hj hw
    have hjw : j * (wordSumSchedule q).width < (sturmLogic2 q a b).width := by omega
    rw [hread _ hjw, sturmLogic2_run D q a b hq hab hj]
  · simp [hjb, AddressedGate.eval]

/-- Each prefix-count word contains the number of negative steps preceding its position. -/
theorem sturmLogic3_run (hq : 0 < q) (hab : a + b ≤ 2 ^ q) {i bit : ℕ} (hi : i < 2 ^ q)
    (hbit : bit < 2 ^ q) :
    (sturmLogic3 q a b).contents (sturmArmRecordBits D q) (sturmLogic3 q a b).depth
      (i * (wordSumSchedule q).width + bit) = modularBit ((D.count q a b i : ℕ) : Word q) ⟨bit,
        hbit⟩ := by
  let C := prefixCountSchedule q
  let o2 := (sturmLogic2 q a b).contents (sturmArmRecordBits D q) (sturmLogic2 q a b).depth
  have hres : C.resultCount = 2 ^ q * (wordSumSchedule q).width := rfl
  have hSw : 2 ^ q ≤ (wordSumSchedule q).width := by
    have : (wordSumSchedule q).resultCount = 2 ^ q := rfl
    exact this ▸ (wordSumSchedule q).resultCount_le
  have hk : i * (wordSumSchedule q).width + bit < C.width := by
    have hC := C.resultCount_le
    rw [hres] at hC
    exact lt_of_lt_of_le
      (block_address_lt (⟨i, hi⟩ : Fin (2 ^ q)) (⟨bit, by omega⟩ : Fin (wordSumSchedule
        q).width)) hC
  rw [LayerSchedule.extendWith_core _ _ _ _ hk]
  have h := prefixCountSchedule_contents (fun k : Fin (2 ^ q) =>
    (sturmStepGate q b (2 ^ q - 1 - k.val) 0).eval o2) ⟨i, hi⟩ ⟨bit, hbit⟩
  refine h.trans ?_
  congr 2
  unfold prefixFlagCount SturmArmData.count
  rw [Fin.sum_univ_eq_sum_range (fun k => if k < i ∧ (sturmStepGate q b (2 ^ q - 1 - k)
    0).eval o2 = true
    then 1 else 0)]
  apply Finset.sum_congr rfl
  intro k hk'
  have hkn := Finset.mem_range.mp hk'
  rw [sturmStepGate_eval D q a b hq hab (by omega) 0 o2 (fun k _ => by rw [zero_add])]

end Stages

end RelativizedClasses
