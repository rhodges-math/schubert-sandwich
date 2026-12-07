import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Factor.Moments

/-! # Factors layer: moment bank, gather, Newton bank

The moment bank's records `0, …, k` are gathered into `gaussianFractionRecordsBits`, and each
Newton arm `j < k` outputs the word of `⌊2^prec · c_j⌋`. -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Read one record of the moment bank. -/
theorem factorMomentBank_read {q d k r c m : ℕ} (side : Bool) (band : ℕ) (hd : 0 < d) (hq : 4 ≤ q)
    (hW : factorMomentWords d r c m < taylorBankHalf q) (hk : k ≤ d)
    (rec : GaussianScaledPolynomial) (hrec : rec.numerator.natDegree ≤ d) (z : GaussianFraction)
    (x0 slopeValue : ℚ) (hz : z.value = algebraMap ℚ GaussianRational x0)
    (hs : (factorSlope d band hd).value = algebraMap ℚ GaussianRational slopeValue)
    (hband : 2 * band + 1 < 2 ^ (2 ^ q)) (hslope : 2 * d * (2 * d + 1) < 2 ^ (2 ^ q))
    (havoid :
      let triangle := neffSplitTriangle side (x0 : ℝ)
        (neffGeometricRadius (factorBudget d r c m).denominator (factorBudget d r c m).startBits
          (factorBudget d r c m).samples) (slopeValue : ℝ)
      let poly := rec.value.map GaussianRational.toComplex
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        poly.eval (contourPoint triangle.first triangle.second t) ≠ 0 ∧
          poly.eval (contourPoint triangle.second triangle.third t) ≠ 0 ∧
          poly.eval (contourPoint triangle.first triangle.third t) ≠ 0)
    (x : Fin (scaledPolynomialRecordWidth q + neffSelectionWidth q) → Bool)
    (hx : ∀ i (hi : i < scaledPolynomialRecordWidth q), x ⟨i, by omega⟩ = scaledPolynomialRecordBits
      rec ⟨i, hi⟩)
    (hzx : ∀ j (hj : j < 3 * 2 ^ q), x ⟨scaledPolynomialRecordWidth q + 1 + j, by
      unfold neffSelectionWidth; omega⟩ = gaussianFractionRecordBits z ⟨j, hj⟩)
    (hb : ∀ j (hj : j < 2 ^ q), x ⟨factorBandBase q + j, by
      unfold neffSelectionWidth factorBandBase; omega⟩ = band.testBit j)
    (j : Fin (k + 1)) (i : Fin (3 * 2 ^ q)) :
    (factorMomentBank q d k r c m side).contents x (factorMomentBank q d k r c m side).depth
      (j.val * factorMomentArmWidth q d r c m side + i.val) =
      gaussianFractionRecordBits (factorMoment d r c m side rec z band hd j.val) i := by
  have hdims := factorMomentArm_dims q d r c m side
  have hL (j : Fin (k + 1)) := LayerSchedule.literalCount_eq_of_dims (hdims j.val 0)
  have hWd (j : Fin (k + 1)) := LayerSchedule.width_eq_of_dims (hdims j.val 0)
  have hD (j : Fin (k + 1)) := LayerSchedule.depth_eq_of_dims (hdims j.val 0)
  have hi : i.val < (factorMomentArm q d r c m side 0).width :=
    lt_of_lt_of_le i.isLt (factorMomentArm q d r c m side 0).resultCount_le
  have e := broadcastFamily_contents (family := factorMomentArm q d r c m side) hL hWd hD x
    j ⟨i.val, hi⟩
  unfold factorMomentArmWidth
  refine e.trans ?_
  have ev := factorMomentArm_eval side j.val band hd hq hW (by omega) rec hrec z x0 slopeValue
    hz hs hband
    hslope havoid (x ∘ Fin.cast (hL j)) hx hzx hb i
  rw [LayerSchedule.eval_eq_contents] at ev
  rw [← hD j]
  exact ev

/-- The gathered records are the packed moment records `0, …, k`. -/
theorem factorMomentGather_load {q d k r c m : ℕ} (side : Bool) (band : ℕ) (hd : 0 < d) (hq : 4 ≤ q)
    (hW : factorMomentWords d r c m < taylorBankHalf q) (hk : k ≤ d)
    (rec : GaussianScaledPolynomial) (hrec : rec.numerator.natDegree ≤ d) (z : GaussianFraction)
    (x0 slopeValue : ℚ) (hz : z.value = algebraMap ℚ GaussianRational x0)
    (hs : (factorSlope d band hd).value = algebraMap ℚ GaussianRational slopeValue)
    (hband : 2 * band + 1 < 2 ^ (2 ^ q)) (hslope : 2 * d * (2 * d + 1) < 2 ^ (2 ^ q))
    (havoid :
      let triangle := neffSplitTriangle side (x0 : ℝ)
        (neffGeometricRadius (factorBudget d r c m).denominator (factorBudget d r c m).startBits
          (factorBudget d r c m).samples) (slopeValue : ℝ)
      let poly := rec.value.map GaussianRational.toComplex
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        poly.eval (contourPoint triangle.first triangle.second t) ≠ 0 ∧
          poly.eval (contourPoint triangle.second triangle.third t) ≠ 0 ∧
          poly.eval (contourPoint triangle.first triangle.third t) ≠ 0)
    (x : Fin (scaledPolynomialRecordWidth q + neffSelectionWidth q) → Bool)
    (hx : ∀ i (hi : i < scaledPolynomialRecordWidth q), x ⟨i, by omega⟩ = scaledPolynomialRecordBits
      rec ⟨i, hi⟩)
    (hzx : ∀ j (hj : j < 3 * 2 ^ q), x ⟨scaledPolynomialRecordWidth q + 1 + j, by
      unfold neffSelectionWidth; omega⟩ = gaussianFractionRecordBits z ⟨j, hj⟩)
    (hb : ∀ j (hj : j < 2 ^ q), x ⟨factorBandBase q + j, by
      unfold neffSelectionWidth factorBandBase; omega⟩ = band.testBit j) :
    (fun w : Fin ((k + 1) * (3 * 2 ^ q)) =>
      (factorMomentGather q (factorMomentArmWidth q d r c m side) w.val).eval
        ((factorMomentBank q d k r c m side).contents x (factorMomentBank q d k r c m
          side).depth)) =
      gaussianFractionRecordsBits (fun j : Fin (k + 1) => factorMoment d r c m side rec z band
        hd j.val) := by
  funext w
  obtain ⟨slot, bit, e⟩ := exists_block_address w
  unfold factorMomentGather
  rw [AddressedGate.eval, e, block_address_div slot bit, block_address_mod slot bit,
    factorMomentBank_read side band hd hq hW hk rec hrec z x0 slopeValue hz hs hband hslope
      havoid x hx hzx hb
      slot bit]
  have hw : w = ⟨slot.val * (3 * 2 ^ q) + bit.val, block_address_lt slot bit⟩ := Fin.ext e
  rw [hw]
  have r := gaussianFractionRecordsBits_block_read
    (fun j : Fin (k + 1) => factorMoment d r c m side rec z band hd j.val) slot bit
  rw [bitSource_read _ _ (block_address_lt slot bit)] at r
  exact r.symm

/-- Read one Newton arm. -/
theorem factorNewtonBank_read {q k prec cap : ℕ} (hbank : 5 * (k + 1) < 2 ^ q)
    (hdivide : fixedScaleDivisionCapacity (factorDivisionWidth q + 1) (factorDivisionWidth
      q) < 2 ^ q)
    (hwidth : newtonIntegerDeterminantBits k cap + prec ≤ factorDivisionWidth q)
    (a : Fin (k + 1) → GaussianFraction) (ha : ∀ j, (a j).Fits cap) (j : Fin k) (bit : Fin
      (2 ^ q)) :
    (factorNewtonBank q k prec).contents (gaussianFractionRecordsBits a) (factorNewtonBank
      q k prec).depth
      (j.val * factorNewtonArmWidth q k prec + bit.val) =
      modularBit ((⌊(2 : ℚ) ^ prec * (rationalNeffFactor k (gaussianMomentStream a)).coeff
        j.val⌋ : ℤ) :
        Word q) bit := by
  have hdims (j : ℕ) := newtonRoundedCoefficientSchedule_dims q k j 0 (factorDivisionWidth q) prec
  have hL (j : Fin k) := LayerSchedule.literalCount_eq_of_dims (hdims j.val)
  have hWd (j : Fin k) := LayerSchedule.width_eq_of_dims (hdims j.val)
  have hD (j : Fin k) := LayerSchedule.depth_eq_of_dims (hdims j.val)
  have hi : bit.val < (newtonRoundedCoefficientSchedule q k 0 (factorDivisionWidth q) prec).width :=
    lt_of_lt_of_le bit.isLt (newtonRoundedCoefficientSchedule q k 0 (factorDivisionWidth q)
      prec).resultCount_le
  have e := broadcastFamily_contents
    (family := fun j => newtonRoundedCoefficientSchedule q k j (factorDivisionWidth q)
      prec) hL hWd hD
    (gaussianFractionRecordsBits a) j ⟨bit.val, hi⟩
  unfold factorNewtonArmWidth
  refine e.trans ?_
  have ev := newtonRoundedCoefficientSchedule_eval j.isLt hbank hdivide hwidth a ha bit
  rw [LayerSchedule.eval_eq_contents] at ev
  rw [← hD j]
  exact ev

end RelativizedClasses
