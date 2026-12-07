import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Factor.Schedule

/-! # Factors layer: the packet of one moment arm

The factor input (node record, then selection word) is routed to the packet
`splitMomentInputs (rec.momentNumerator moment) rec z slope` of `fractionSplitMomentSchedule`,
where `slope` is the record `(2·band+1, 0, 2d(2d+1))`. -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The slope record of a band at degree `d`. -/
def factorSlope (d band : ℕ) (hd : 0 < d) : GaussianFraction :=
  ⟨2 * band + 1, 0, 2 * d * (2 * d + 1), by positivity⟩

/-- The encoded slope equals the rational slope chosen for the split band. -/
theorem factorSlope_value (d : ℕ) (hd : 0 < d) (s : RationalNeffSplit) :
    (factorSlope d s.band hd).value = algebraMap ℚ GaussianRational (s.slope d) := by
  have hd' : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have h2 : (2 * (d : ℚ) + 1) ≠ 0 := by positivity
  apply QuadraticAlgebra.ext
  · simp only [factorSlope, GaussianFraction.value, RationalNeffSplit.slope, RationalNeffSplit.low,
      RationalNeffSplit.high, QuadraticAlgebra.algebraMap_re, neffBandDenominator]
    push_cast
    field_simp
    ring
  · simp [factorSlope, GaussianFraction.value]

/-- A natural number below the word modulus reads its binary digits. -/
theorem modularBit_natCast_of_lt {w n : ℕ} (hn : n < 2 ^ w) (i : Fin w) :
    modularBit ((n : ℕ) : ZMod (2 ^ w)) i = n.testBit i.val := by
  unfold modularBit
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn]

/-! ## Reading packets -/

/-- The first moment-input block holds the first polynomial record. -/
theorem splitMomentInputs_first {q : ℕ} (p r : GaussianScaledPolynomial) (c s : GaussianFraction)
    (i : ℕ) (hi : i < scaledPolynomialRecordWidth q) :
    splitMomentInputs (q := q) p r c s ⟨i, by
      show _ < 2 * scaledPolynomialRecordWidth q + 2 * (3 * 2 ^ q)
      omega⟩ = scaledPolynomialRecordBits p ⟨i, hi⟩ := by
  unfold splitMomentInputs LayerSchedule.carryInputs
  rw [dite_eq_left (show i < 2 * scaledPolynomialRecordWidth q by omega),
    bitSource_read _ i (by show i < 2 * scaledPolynomialRecordWidth q; omega)]
  unfold panelPolynomialPair carryInputs
  rw [dite_eq_left hi]
  rfl

/-- The second moment-input block holds the second polynomial record. -/
theorem splitMomentInputs_second {q : ℕ} (p r : GaussianScaledPolynomial) (c s : GaussianFraction)
    (i : ℕ) (hi : i < scaledPolynomialRecordWidth q) :
    splitMomentInputs (q := q) p r c s ⟨scaledPolynomialRecordWidth q + i, by
      show _ < 2 * scaledPolynomialRecordWidth q + 2 * (3 * 2 ^ q)
      omega⟩ =
      scaledPolynomialRecordBits r ⟨i, hi⟩ := by
  unfold splitMomentInputs LayerSchedule.carryInputs
  rw [dite_eq_left (show scaledPolynomialRecordWidth q + i < 2 * scaledPolynomialRecordWidth q by
    omega),
    bitSource_read _ _ (by
      show scaledPolynomialRecordWidth q + i < 2 * scaledPolynomialRecordWidth q
      omega)]
  unfold panelPolynomialPair carryInputs
  rw [dite_eq_right (show ¬ scaledPolynomialRecordWidth q + i < scaledPolynomialRecordWidth q by
    omega)]
  unfold scaledPolynomialRecordBits
  congr 1
  apply Fin.ext
  show scaledPolynomialRecordWidth q + i - scaledPolynomialRecordWidth q = i
  omega

/-- The third moment-input block holds the contour center record. -/
theorem splitMomentInputs_center {q : ℕ} (p r : GaussianScaledPolynomial) (c s : GaussianFraction)
    (j : ℕ) (hj : j < 3 * 2 ^ q) :
    splitMomentInputs (q := q) p r c s ⟨2 * scaledPolynomialRecordWidth q + j, by
      show _ < 2 * scaledPolynomialRecordWidth q + 2 * (3 * 2 ^ q)
      omega⟩ =
      gaussianFractionRecordBits c ⟨j, hj⟩ := by
  unfold splitMomentInputs LayerSchedule.carryInputs
  rw [dite_eq_right (show ¬ 2 * scaledPolynomialRecordWidth q + j < 2 * scaledPolynomialRecordWidth
    q by omega)]
  unfold carryInputs
  rw [dite_eq_left (show 2 * scaledPolynomialRecordWidth q + j - 2 * scaledPolynomialRecordWidth
    q < 3 * 2 ^ q by
    omega)]
  congr 1
  apply Fin.ext
  show 2 * scaledPolynomialRecordWidth q + j - 2 * scaledPolynomialRecordWidth q = j
  omega

/-- The fourth moment-input block holds the rational slope record. -/
theorem splitMomentInputs_slope {q : ℕ} (p r : GaussianScaledPolynomial) (c s : GaussianFraction)
    (j : ℕ) (hj : j < 3 * 2 ^ q) :
    splitMomentInputs (q := q) p r c s ⟨2 * scaledPolynomialRecordWidth q + 3 * 2 ^ q + j,
      by show _ < 2 * scaledPolynomialRecordWidth q + 2 * (3 * 2 ^ q); omega⟩ =
      gaussianFractionRecordBits s ⟨j, hj⟩ := by
  unfold splitMomentInputs LayerSchedule.carryInputs
  rw [dite_eq_right (show ¬ 2 * scaledPolynomialRecordWidth q + 3 * 2 ^ q + j <
    2 * scaledPolynomialRecordWidth q by omega)]
  unfold carryInputs
  rw [dite_eq_right (show ¬ 2 * scaledPolynomialRecordWidth q + 3 * 2 ^ q + j -
    2 * scaledPolynomialRecordWidth q < 3 * 2 ^ q by omega)]
  congr 1
  apply Fin.ext
  show 2 * scaledPolynomialRecordWidth q + 3 * 2 ^ q + j - 2 * scaledPolynomialRecordWidth q
    - 3 * 2 ^ q = j
  omega

/-- The three words of the slope record. -/
theorem factorSlope_bits {q d band : ℕ} (hd : 0 < d) (hband : 2 * band + 1 < 2 ^ (2 ^ q))
    (hslope : 2 * d * (2 * d + 1) < 2 ^ (2 ^ q)) (j : ℕ) (hj : j < 3 * 2 ^ q) :
    gaussianFractionRecordBits (q := q) (factorSlope d band hd) ⟨j, hj⟩ =
      if j < 2 ^ q then (2 * band + 1).testBit j
      else if j < 2 * 2 ^ q then false
      else (2 * d * (2 * d + 1)).testBit (j - 2 * 2 ^ q) := by
  by_cases h0 : j < 2 ^ q
  · rw [ite_eq_left h0]
    have e := gaussianFractionRecordBits_at (q := q) (factorSlope d band hd) 0 ⟨j, h0⟩
    have hidx : (⟨j, hj⟩ : Fin (3 * 2 ^ q)) = ⟨(0 : Fin 3).val * 2 ^ q + j, block_address_lt
      (0 : Fin 3) ⟨j, h0⟩⟩ :=
      Fin.ext (by simp)
    rw [hidx, e]
    have hw : (gaussianFractionInputWord (factorSlope d band hd) (GaussianFraction.ofInt 0 0)
      (0 : Fin 3).val) =
        ((2 * band + 1 : ℕ) : ℤ) := by
      simp [gaussianFractionInputWord, factorSlope]
    rw [hw, Int.cast_natCast, modularBit_natCast_of_lt hband]
  · rw [ite_eq_right h0]
    by_cases h1 : j < 2 * 2 ^ q
    · rw [ite_eq_left h1]
      have e := gaussianFractionRecordBits_at (q := q) (factorSlope d band hd) 1 ⟨j - 2 ^ q,
        by omega⟩
      have hidx : (⟨j, hj⟩ : Fin (3 * 2 ^ q)) =
          ⟨(1 : Fin 3).val * 2 ^ q + (j - 2 ^ q), block_address_lt (1 : Fin 3) ⟨j - 2 ^ q,
            by omega⟩⟩ :=
        Fin.ext (by simp; omega)
      rw [hidx, e]
      have hw : (gaussianFractionInputWord (factorSlope d band hd) (GaussianFraction.ofInt 0 0)
        (1 : Fin 3).val) =
          ((0 : ℕ) : ℤ) := by
        simp [gaussianFractionInputWord, factorSlope]
      rw [hw, Int.cast_natCast, modularBit_natCast_of_lt (by positivity)]
      exact Nat.zero_testBit _
    · rw [ite_eq_right h1]
      have e := gaussianFractionRecordBits_at (q := q) (factorSlope d band hd) 2 ⟨j - 2 * 2 ^ q,
        by omega⟩
      have hidx : (⟨j, hj⟩ : Fin (3 * 2 ^ q)) =
          ⟨(2 : Fin 3).val * 2 ^ q + (j - 2 * 2 ^ q), block_address_lt (2 : Fin 3) ⟨j - 2 * 2 ^ q,
            by omega⟩⟩ :=
        Fin.ext (by simp; omega)
      rw [hidx, e]
      have hw : (gaussianFractionInputWord (factorSlope d band hd) (GaussianFraction.ofInt 0 0)
        (2 : Fin 3).val) =
          ((2 * d * (2 * d + 1) : ℕ) : ℤ) := by
        simp [gaussianFractionInputWord, factorSlope]
      rw [hw, Int.cast_natCast, modularBit_natCast_of_lt hslope]

/-! ## The two arms of the frame -/

/-- The numerator arm writes the polynomial used in the numerator of the requested contour
moment. -/
theorem factorNumeratorArm_eval {q moment degree : ℕ} (hq : 1 < 2 ^ q) (hdeg : degree < 2 ^ q)
    (rec : GaussianScaledPolynomial) (hrec : rec.numerator.natDegree ≤ degree)
    (x : Fin (scaledPolynomialRecordWidth q + neffSelectionWidth q) → Bool)
    (hx : ∀ i (hi : i < scaledPolynomialRecordWidth q), x ⟨i, by omega⟩ = scaledPolynomialRecordBits
      rec ⟨i, hi⟩)
    (i : Fin (scaledPolynomialRecordWidth q)) :
    (factorNumeratorArm q moment).circuit.eval x i = scaledPolynomialRecordBits (rec.momentNumerator
      moment) i := by
  refine (eval_routeInto_copy_pt (source := bitSource (scaledPolynomialRecordWidth q +
    neffSelectionWidth q))
    (target := momentNumeratorSchedule q moment) x (scaledPolynomialRecordBits rec) ?_ i).trans
    (momentNumeratorSchedule_eval hq rec hrec hdeg moment i)
  intro j
  have hj : j.val < scaledPolynomialRecordWidth q := j.isLt
  change (bitSource (scaledPolynomialRecordWidth q + neffSelectionWidth q)).contents x 0 j.val = _
  rw [bitSource_read x j.val (by omega)]
  exact hx j.val hj

/-- One wire of the node record, center and slope arm. -/
theorem factorRestArm_contents {q d : ℕ} (x : Fin (scaledPolynomialRecordWidth q +
    neffSelectionWidth q) → Bool)
    (k : ℕ) (hk : k < scaledPolynomialRecordWidth q + 2 * (3 * 2 ^ q)) :
    (factorRestArm q d).contents x (factorRestArm q d).depth k =
      (factorRestRoute q d k).eval ((bitSource (scaledPolynomialRecordWidth q + neffSelectionWidth
        q)).contents x 0) := by
  rw [LayerSchedule.routeInto_contents (bitSource (scaledPolynomialRecordWidth q +
    neffSelectionWidth q))
    (bitSource (scaledPolynomialRecordWidth q + 2 * (3 * 2 ^ q))) (factorRestRoute q d)]
  exact bitSource_read _ k hk

/-! ## The frame -/

/-- The frame loads the moment numerator, original polynomial, center and rational slope. -/
theorem factorMomentFrame_load {q d moment degree band : ℕ} (hd : 0 < d) (hq : 1 < 2 ^ q)
    (hdeg : degree < 2 ^ q) (rec : GaussianScaledPolynomial) (hrec : rec.numerator.natDegree
      ≤ degree)
    (z : GaussianFraction) (hband : 2 * band + 1 < 2 ^ (2 ^ q))
    (hslope : 2 * d * (2 * d + 1) < 2 ^ (2 ^ q))
    (x : Fin (scaledPolynomialRecordWidth q + neffSelectionWidth q) → Bool)
    (hx : ∀ i (hi : i < scaledPolynomialRecordWidth q), x ⟨i, by omega⟩ = scaledPolynomialRecordBits
      rec ⟨i, hi⟩)
    (hz : ∀ j (hj : j < 3 * 2 ^ q), x ⟨scaledPolynomialRecordWidth q + 1 + j, by
      unfold neffSelectionWidth; omega⟩ = gaussianFractionRecordBits z ⟨j, hj⟩)
    (hb : ∀ j (hj : j < 2 ^ q), x ⟨factorBandBase q + j, by
      unfold neffSelectionWidth factorBandBase; omega⟩ = band.testBit j) :
    (fun i : Fin (2 * scaledPolynomialRecordWidth q + 2 * (3 * 2 ^ q)) =>
      (factorMomentFrame q d moment).contents x (factorMomentFrame q d moment).depth i.val) =
      splitMomentInputs (rec.momentNumerator moment) rec z (factorSlope d band hd) := by
  funext i
  have hi := i.isLt
  by_cases h1 : i.val < scaledPolynomialRecordWidth q
  · have out := LayerSchedule.parallelPair_left (a := factorNumeratorArm q moment) (b :=
      factorRestArm q d)
      rfl x ⟨i.val, h1⟩
    rw [LayerSchedule.eval_eq_contents, LayerSchedule.eval_eq_contents] at out
    have num := factorNumeratorArm_eval (moment := moment) hq hdeg rec hrec x hx ⟨i.val, h1⟩
    rw [LayerSchedule.eval_eq_contents] at num
    exact out.trans (num.trans (splitMomentInputs_first _ _ _ _ i.val h1).symm)
  · let k := i.val - scaledPolynomialRecordWidth q
    have hk : k < scaledPolynomialRecordWidth q + 2 * (3 * 2 ^ q) := by omega
    have out := LayerSchedule.parallelPair_right (a := factorNumeratorArm q moment) (b :=
      factorRestArm q d)
      rfl x ⟨k, hk⟩
    rw [LayerSchedule.eval_eq_contents, LayerSchedule.eval_eq_contents] at out
    have E : i.val = scaledPolynomialRecordWidth q + k := by omega
    have hiE : i = ⟨scaledPolynomialRecordWidth q + k, by omega⟩ := Fin.ext E
    rw [hiE]
    refine out.trans ?_
    refine (factorRestArm_contents (d := d) x k hk).trans ?_
    unfold factorRestRoute
    by_cases h2 : k < scaledPolynomialRecordWidth q
    · rw [ite_eq_left h2, AddressedGate.eval, bitSource_read x k (by omega), hx k h2]
      exact (splitMomentInputs_second _ _ _ _ k h2).symm
    · rw [ite_eq_right h2]
      by_cases h3 : k < scaledPolynomialRecordWidth q + 3 * 2 ^ q
      · rw [ite_eq_left h3, AddressedGate.eval, bitSource_read x _ (by
          unfold neffSelectionWidth; omega)]
        have e := hz (k - scaledPolynomialRecordWidth q) (by omega)
        refine e.trans ?_
        have c := splitMomentInputs_center (q := q) (rec.momentNumerator moment) rec z
          (factorSlope d band hd)
          (k - scaledPolynomialRecordWidth q) (by omega)
        refine c.symm.trans ?_
        congr 1
        apply Fin.ext
        simp only
        omega
      · rw [ite_eq_right h3]
        let j := k - (scaledPolynomialRecordWidth q + 3 * 2 ^ q)
        have hj : j < 3 * 2 ^ q := by omega
        have c := splitMomentInputs_slope (q := q) (rec.momentNumerator moment) rec z (factorSlope
          d band hd) j hj
        have hidx : (⟨scaledPolynomialRecordWidth q + k, by omega⟩ : Fin (2 *
          scaledPolynomialRecordWidth q +
            2 * (3 * 2 ^ q))) = ⟨2 * scaledPolynomialRecordWidth q + 3 * 2 ^ q + j, by omega⟩ :=
          Fin.ext (by simp only; omega)
        rw [hidx, c, factorSlope_bits hd hband hslope j hj]
        change (factorSlopeGate q d j).eval _ = _
        unfold factorSlopeGate
        by_cases h4 : j < 2 ^ q
        · rw [ite_eq_left h4, ite_eq_left h4]
          by_cases h5 : j = 0
          · rw [ite_eq_left h5, AddressedGate.eval, h5, Nat.testBit_zero]
            simp
          · rw [ite_eq_right h5, AddressedGate.eval, bitSource_read x _ (by
              unfold neffSelectionWidth factorBandBase; omega), hb (j - 1) (by omega)]
            have key : (2 * band + 1).testBit j = band.testBit (j - 1) := by
              have hj1 : j = (j - 1) + 1 := by omega
              rw [hj1, Nat.testBit_succ, show (2 * band + 1) / 2 = band by omega,
                Nat.add_sub_cancel]
            exact key.symm
        · rw [ite_eq_right h4, ite_eq_right h4]
          by_cases h5 : j < 2 * 2 ^ q
          · rw [ite_eq_left h5, ite_eq_left h5, AddressedGate.eval]
          · rw [ite_eq_right h5, ite_eq_right h5, AddressedGate.eval]

end RelativizedClasses
