import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Factor.Frame

/-! # Factors layer: the moment bank

Each arm of `factorMomentBank` evaluates the exact contour moment record
`factorMoment … moment = fractionSplitMoment (rec.momentNumerator moment) rec side z slope …`
with the budget's own counts, and the gather route packs the records `0, …, k` consecutively. -/

namespace RelativizedClasses

open Complexity PolynomialSystems Polynomial

/-- The word allocation that the contour moment schedule needs. -/
def factorMomentWords (d r c m : ℕ) : ℕ :=
  2 * d + 1 + ((factorBudget d r c m).taylorOrder + 1) * (d + 1) + (factorBudget d r c m).samples +
    2 * ((factorBudget d r c m).piPrecision + 2) + 2

/-- The factor budget uses a positive denominator at positive degree. -/
theorem factorBudget_denominator_pos {d : ℕ} (hd : 0 < d) (r c m : ℕ) :
    0 < (factorBudget d r c m).denominator := by
  unfold NeffPanelBudget.denominator factorBudget
  positivity

/-- The exact moment record of one arm. -/
noncomputable def factorMoment (d r c m : ℕ) (side : Bool) (rec : GaussianScaledPolynomial)
    (z : GaussianFraction) (band : ℕ) (hd : 0 < d) (moment : ℕ) : GaussianFraction :=
  fractionSplitMoment (rec.momentNumerator moment) rec side z (factorSlope d band hd)
    (factorBudget d r c m).denominator (factorBudget_denominator_pos hd r c m)
    (factorBudget d r c m).startBits (factorBudget d r c m).samples (2 * d) d
    (factorBudget d r c m).taylorOrder ((factorBudget d r c m).piPrecision + 2)
      (factorPiDepth d r c m)

/-- Half the Taylor bank's slots fit within its full modular capacity. -/
theorem taylorBankHalf_le (q : ℕ) : taylorBankHalf q ≤ 2 ^ q :=
  Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)

/-- A strict power-of-two bound controls the bit length of the successor. -/
theorem size_succ_le {n q : ℕ} (h : n + 1 < 2 ^ q) : (n + 1).size ≤ q := Nat.size_le.mpr h

/-- The bit length of a successor gives an upper power-of-two bound on it. -/
theorem succ_le_two_pow_size (n : ℕ) : n + 1 ≤ 2 ^ (n + 1).size := (Nat.lt_size_self _).le

/-- The input hypotheses of one moment arm. -/
theorem factorMomentArm_eval {q d r c m : ℕ} (side : Bool) (moment band : ℕ) (hd : 0 < d)
    (hq : 4 ≤ q)
    (hW : factorMomentWords d r c m < taylorBankHalf q) (hmoment : moment ≤ d)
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
    (i : Fin (3 * 2 ^ q)) :
    (factorMomentArm q d r c m side moment).circuit.eval x i =
      gaussianFractionRecordBits (factorMoment d r c m side rec z band hd moment) i := by
  have htb := taylorBankHalf_le q
  have hq1 : 1 < 2 ^ q := Nat.one_lt_two_pow (by omega)
  have hW' : factorMomentWords d r c m < 2 ^ q := hW.trans_le htb
  unfold factorMomentWords at hW hW'
  have hTd : (factorBudget d r c m).taylorOrder * d ≤
      ((factorBudget d r c m).taylorOrder + 1) * (d + 1) := by nlinarith
  have hTd' : (factorBudget d r c m).taylorOrder ≤
      ((factorBudget d r c m).taylorOrder + 1) * (d + 1) := by nlinarith
  have hd2 : d < 2 ^ q := by omega
  have hp' : (rec.momentNumerator moment).numerator.natDegree ≤ 2 * d :=
    (GaussianScaledPolynomial.momentNumerator_natDegree_le rec moment d hrec).trans (by omega)
  have hload := factorMomentFrame_load (moment := moment) hd hq1 hd2 rec hrec z hband hslope
    x hx hzx hb
  have h1 : (factorMomentArm q d r c m side moment).circuit.eval x i =
      (factorContourMoment q d r c m side).circuit.eval
        (splitMomentInputs (rec.momentNumerator moment) rec z (factorSlope d band hd)) i :=
    eval_routeInto_copy_pt (source := factorMomentFrame q d moment)
      (target := factorContourMoment q d r c m side) x
      (splitMomentInputs (rec.momentNumerator moment) rec z (factorSlope d band hd))
      (fun j => congrFun hload j) i
  have h2 := fractionSplitMomentSchedule_eval (q := q) (termDepth := factorTermDepth d r c m)
    (pDegree := 2 * d) (rDegree := d) (order := (factorBudget d r c m).taylorOrder)
    (panelDepth := factorPanelDepth d r c m) (denominator := (factorBudget d r c m).denominator)
    (precision := (factorBudget d r c m).startBits) (samples := (factorBudget d r c m).samples)
    (piDepth := factorPiDepth d r c m) (piPrecision := (factorBudget d r c m).piPrecision)
    hq (size_succ_le (by omega)) (succ_le_two_pow_size _)
    (size_succ_le (by omega)) (succ_le_two_pow_size _)
    (by omega) (by omega) (by omega) (by omega)
    (size_succ_le (by omega)) (succ_le_two_pow_size _) (by omega)
    (rec.momentNumerator moment) rec side z (factorSlope d band hd) x0 slopeValue hz hs hp' hrec
    (factorBudget_denominator_pos hd r c m) havoid i
  rw [h1]
  exact h2

end RelativizedClasses
