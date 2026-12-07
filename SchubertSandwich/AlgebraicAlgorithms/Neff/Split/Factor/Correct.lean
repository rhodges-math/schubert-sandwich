import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Factor.Value
import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Factor.Poly

/-! # Factors layer: correctness at a split node

Under the single word hypothesis `factorWordBudget d r c m w < 2 ^ q`, the schedule
`factorSchedule q d k r c m side` writes the record of `(b.atDegree d).evaluateFactor P s side`. -/

namespace RelativizedClasses

open Complex Complexity PolynomialSystems Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-! ## Reading the factor input -/

/-- The first input block of a factor circuit is the scaled parent polynomial record. -/
theorem factorInputs_rec {q : ℕ} (rec : GaussianScaledPolynomial) (B : NeffPanelBudget) (P : ℚ[X])
    (out : Option (GaussianFraction × RationalNeffSplit)) (i : ℕ) (hi : i <
      scaledPolynomialRecordWidth q) :
    neffFactorInputs (q := q) rec B P out ⟨i, by omega⟩ = scaledPolynomialRecordBits rec ⟨i,
      hi⟩ := by
  unfold neffFactorInputs
  rw [dite_eq_left hi]

/-- The second input block gives the split-selection record. -/
theorem factorInputs_sel {q : ℕ} (rec : GaussianScaledPolynomial) (B : NeffPanelBudget) (P : ℚ[X])
    (out : Option (GaussianFraction × RationalNeffSplit)) (i : ℕ) (hi : scaledPolynomialRecordWidth
      q ≤ i)
    (h : i < scaledPolynomialRecordWidth q + neffSelectionWidth q) :
    neffFactorInputs (q := q) rec B P out ⟨i, h⟩ =
      neffSelectionBit (q := q) B P out ⟨i - scaledPolynomialRecordWidth q, by omega⟩ := by
  unfold neffFactorInputs
  rw [dite_eq_right (show ¬ ((⟨i, h⟩ : Fin _).val < scaledPolynomialRecordWidth q) by
    dsimp only
    omega)]

/-- A successful selection stores its center immediately after the found flag. -/
theorem selectionBit_center {q : ℕ} (B : NeffPanelBudget) (P : ℚ[X]) (z : GaussianFraction)
    (s : RationalNeffSplit) (j : ℕ) (hj : j < 3 * 2 ^ q) :
    neffSelectionBit (q := q) B P (some (z, s)) ⟨1 + j, by unfold neffSelectionWidth; omega⟩ =
      gaussianFractionRecordBits z ⟨j, hj⟩ := by
  unfold neffSelectionBit
  dsimp only
  rw [dite_eq_right (show ¬ (1 + j = 0) by omega), dite_eq_left (show 1 + j < 1 + 3 * 2 ^ q by
    omega)]
  exact congrArg _ (Fin.ext (show 1 + j - 1 = j by omega))

/-- The band field of a fitting selection is the binary index of the band. -/
theorem selectionBit_band {q : ℕ} (B : NeffPanelBudget) (P : ℚ[X]) (z : GaussianFraction)
    (s : RationalNeffSplit) (hband : s.band < 2 ^ (2 ^ q)) (j : ℕ) (hj : j < 2 ^ q) :
    neffSelectionBit (q := q) B P (some (z, s)) ⟨1 + 3 * 2 ^ q + j, by
      unfold neffSelectionWidth; omega⟩ =
      s.band.testBit j := by
  unfold neffSelectionBit
  dsimp only
  rw [dite_eq_right (show ¬ (1 + 3 * 2 ^ q + j = 0) by omega),
    dite_eq_right (show ¬ (1 + 3 * 2 ^ q + j < 1 + 3 * 2 ^ q) by omega),
    ite_eq_left (show 1 + 3 * 2 ^ q + j - (1 + 3 * 2 ^ q) < 2 ^ q by omega),
      modularBit_natCast_of_lt hband]
  congr 1
  show (1 + 3 * 2 ^ q + j - (1 + 3 * 2 ^ q)) % 2 ^ q = j
  rw [show 1 + 3 * 2 ^ q + j - (1 + 3 * 2 ^ q) = j by omega, Nat.mod_eq_of_lt hj]

/-- The factor input carries the center bits at the selection record's center offset. -/
theorem factorInputs_center {q : ℕ} (rec : GaussianScaledPolynomial) (B : NeffPanelBudget)
    (P : ℚ[X])
    (z : GaussianFraction) (s : RationalNeffSplit) (j : ℕ) (hj : j < 3 * 2 ^ q) :
    neffFactorInputs (q := q) rec B P (some (z, s)) ⟨scaledPolynomialRecordWidth q + 1 + j, by
      unfold neffSelectionWidth; omega⟩ = gaussianFractionRecordBits z ⟨j, hj⟩ := by
  rw [factorInputs_sel rec B P _ (scaledPolynomialRecordWidth q + 1 + j) (by omega)]
  exact (congrArg (neffSelectionBit (q := q) B P (some (z, s)))
    (Fin.ext (show scaledPolynomialRecordWidth q + 1 + j - scaledPolynomialRecordWidth q = 1 + j by
      omega))).trans
    (selectionBit_center B P z s j hj)

/-- The factor input carries the band bits after its center record. -/
theorem factorInputs_band {q : ℕ} (rec : GaussianScaledPolynomial) (B : NeffPanelBudget) (P : ℚ[X])
    (z : GaussianFraction) (s : RationalNeffSplit) (hband : s.band < 2 ^ (2 ^ q)) (j : ℕ)
      (hj : j < 2 ^ q) :
    neffFactorInputs (q := q) rec B P (some (z, s)) ⟨factorBandBase q + j, by
      unfold neffSelectionWidth factorBandBase; omega⟩ = s.band.testBit j := by
  rw [factorInputs_sel rec B P _ (factorBandBase q + j) (by unfold factorBandBase; omega)]
  exact (congrArg (neffSelectionBit (q := q) B P (some (z, s)))
    (Fin.ext (show factorBandBase q + j - scaledPolynomialRecordWidth q = 1 + 3 * 2 ^ q + j by
      unfold factorBandBase; omega))).trans (selectionBit_band B P z s hband j hj)

/-! ## Word-size consequences of the budget -/

/-- The fixed division block has room for the required operand width under the word bound. -/
theorem factor_division_room {q X : ℕ} (hq : 9 ≤ q) (h : 256 * (X + 1) ^ 2 < 2 ^ q) :
    X ≤ factorDivisionWidth q ∧
      fixedScaleDivisionCapacity (factorDivisionWidth q + 1) (factorDivisionWidth q) < 2 ^ q := by
  unfold factorDivisionWidth fixedScaleDivisionCapacity
  have ht : 4 ≤ q / 2 := by omega
  have hsplit : 2 ^ (q / 2) = 2 ^ (q / 2 - 2) * 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
    congr 1
    omega
  have hq1 : 2 ^ q ≤ 2 * (2 ^ (q / 2)) ^ 2 := by
    rw [← pow_mul, ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hq2 : (2 ^ (q / 2)) ^ 2 ≤ 2 ^ q := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hA4 : 4 ≤ 2 ^ (q / 2 - 2) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (q / 2 - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [hsplit] at hq1 hq2
  generalize 2 ^ (q / 2 - 2) = A at hq1 hq2 hA4 ⊢
  constructor
  · by_contra hc
    push Not at hc
    nlinarith
  · nlinarith

/-- The determinant bit bound increases with the degree. -/
theorem factor_detBits_mono {k d : ℕ} (h : k ≤ d) (cap : ℕ) :
    newtonIntegerDeterminantBits k cap ≤ newtonIntegerDeterminantBits d cap := by
  unfold newtonIntegerDeterminantBits newtonIntegerEntryBits
  dsimp only
  gcongr

/-- The stored rational slope fits the word bound `4 * d + 2`. -/
theorem factorSlope_fits {d band : ℕ} (hd : 0 < d) (hband : band < 2 * d + 1) :
    (factorSlope d band hd).Fits (4 * d + 2) := by
  have h1 : 4 * d + 2 < 2 ^ (4 * d + 2) := Nat.lt_two_pow_self
  have h2 : 2 * d < 2 ^ (2 * d) := Nat.lt_two_pow_self
  have h3 : 2 * d + 1 < 2 ^ (2 * d + 1) := Nat.lt_two_pow_self
  have h4 : 2 * d * (2 * d + 1) ≤ 2 ^ (4 * d + 2) := by
    calc 2 * d * (2 * d + 1) ≤ 2 ^ (2 * d) * 2 ^ (2 * d + 1) := Nat.mul_le_mul h2.le h3.le
      _ = 2 ^ (4 * d + 1) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ (4 * d + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have habs : (((2 * (band : ℤ) + 1).natAbs : ℕ) : ℤ) = 2 * band + 1 := Int.natAbs_of_nonneg
    (by positivity)
  refine ⟨?_, h4⟩
  show (2 * (band : ℤ) + 1).natAbs + (0 : ℤ).natAbs ≤ 2 ^ (4 * d + 2)
  rw [Int.natAbs_zero, add_zero]
  omega

/-- All word facts used by the schedule. -/
theorem factor_budget_facts {q d r c m w : ℕ} (hB : factorWordBudget d r c m w < 2 ^ q) :
    9 ≤ q ∧ factorMomentWords d r c m < taylorBankHalf q ∧ 8 * (d + 1) < 2 ^ q ∧
      4 * d * (2 * d + 1) < 2 ^ q ∧ (factorBudget d r c m).roundPrecision < 2 ^ q ∧
      factorNewtonBits d r c m w ≤ factorDivisionWidth q ∧
      fixedScaleDivisionCapacity (factorDivisionWidth q + 1) (factorDivisionWidth q) < 2 ^ q := by
  unfold factorWordBudget at hB
  have hq : 9 ≤ q := by
    by_contra hc
    have : 2 ^ q ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hX : 256 * (factorNewtonBits d r c m w + 1) ^ 2 < 2 ^ q := by omega
  obtain ⟨h1, h2⟩ := factor_division_room hq hX
  have hhalf : 2 ^ q = 2 * taylorBankHalf q := by
    unfold taylorBankHalf
    rw [← pow_succ']
    congr 1
    omega
  exact ⟨hq, by omega, by omega, by omega, by omega, h1, h2⟩

/-! ## Correctness -/

/-- The factor schedule reads a polynomial record followed by a selection record. -/
theorem factorSchedule_literalCount (q d k r c m : ℕ) (side : Bool) :
    (factorSchedule q d k r c m side).literalCount = scaledPolynomialRecordWidth q +
      neffSelectionWidth q :=
  rfl

/-- The factor schedule returns one scaled polynomial record. -/
theorem factorSchedule_resultCount (q d k r c m : ℕ) (side : Bool) :
    (factorSchedule q d k r c m side).resultCount = scaledPolynomialRecordWidth q :=
  rfl

/-- The factor schedule writes the dyadically rounded factor on the selected side of a valid
split. -/
theorem factor_correct {q d k : ℕ} (side : Bool) (b : NeffRecursionBudget) (radius separation : ℝ)
    (rec : GaussianScaledPolynomial) (P : ℚ[X]) (w : ℕ) (s : RationalNeffSplit)
      (z : GaussianFraction)
    (hguard : b.Guard radius separation) (hP : b.Valid radius separation P) (hd2 : 2 ≤ d)
      (hPd : P.natDegree = d)
    (hrecv : rec.value = P.map (algebraMap ℚ GaussianRational)) (hrec : rec.numerator.natDegree ≤ d)
    (hfits : rec.FitsPrefix (d + 1) w) (hsel : (b.atDegree d).select P = some s)
    (hzv : z.value = algebraMap ℚ GaussianRational s.center) (hzf : z.Fits w)
    (hk : k = (b.atDegree d).coneDegree (P.map (algebraMap ℚ GaussianRational)) s side)
    (hB : factorWordBudget d b.radiusBits b.clearanceBits b.matchingBits w < 2 ^ q) :
    ∃ child : GaussianScaledPolynomial,
      child.value = ((b.atDegree d).evaluateFactor P s side).map (algebraMap ℚ GaussianRational) ∧
      (∀ j, (child.numerator.coeff j).im = 0) ∧ child.numerator.natDegree ≤ k ∧
      (∀ j, (child.numerator.coeff j).re.natAbs <
        2 ^ factorChildBits d b.radiusBits b.clearanceBits b.matchingBits) ∧
      child.denominator < 2 ^ factorChildBits d b.radiusBits b.clearanceBits b.matchingBits ∧
      ∀ j : Fin (scaledPolynomialRecordWidth q),
        (factorSchedule q d k b.radiusBits b.clearanceBits b.matchingBits side).contents
          (fun i => neffFactorInputs (q := q) rec (b.atDegree d) P (some (z, s))
            (Fin.cast (factorSchedule_literalCount q d k b.radiusBits b.clearanceBits
              b.matchingBits side) i))
          (factorSchedule q d k b.radiusBits b.clearanceBits b.matchingBits side).depth j.val =
          scaledPolynomialRecordBits child j := by
  have hd : 0 < d := by omega
  have hdeg : 2 ≤ P.natDegree := by omega
  have hsel' : (b.atDegree P.natDegree).select P = some s := by rw [hPd]; exact hsel
  obtain ⟨hband, havoid0⟩ := factor_select_avoid hguard hP hdeg hsel' side
  obtain ⟨hval, hcdeg⟩ := factor_child_valid hguard hP hdeg hsel' side
  rw [hPd] at hband havoid0 hval hcdeg
  obtain ⟨hq9, hW, h8, h4, hprec, hX, hdivide⟩ := factor_budget_facts hB
  -- the recovered factor
  have hEdef : (b.atDegree d).evaluateFactor P s side = roundPolynomialDyadic
      (rationalNeffFactor k ((b.atDegree d).evaluateMoment (P.map (algebraMap ℚ GaussianRational))
        s side))
      (b.atDegree d).roundPrecision := by
    unfold NeffPanelBudget.evaluateFactor
    dsimp only
    rw [← hk]
  have hmon0 := factor_rationalNeffFactor_monic k
    ((b.atDegree d).evaluateMoment (P.map (algebraMap ℚ GaussianRational)) s side)
  have hkd : k ≤ d := by
    have h := factor_round_natDegree hmon0.1 hmon0.2 (b.atDegree d).roundPrecision
    rw [← hEdef] at h
    omega
  have hmom : ∀ j ≤ k, (b.atDegree d).evaluateMoment (P.map (algebraMap ℚ GaussianRational))
    s side j =
      gaussianMomentStream (factorMoments d b.radiusBits b.clearanceBits b.matchingBits side rec z
        s.band hd k) j := by
    intro j hj
    unfold gaussianMomentStream
    rw [dite_eq_left (by omega)]
    show _ = (factorMoment d b.radiusBits b.clearanceBits b.matchingBits side rec z s.band
      hd j).value
    have hp' : (rec.momentNumerator j).numerator.natDegree ≤ 2 * d :=
      (GaussianScaledPolynomial.momentNumerator_natDegree_le rec j d hrec).trans (by omega)
    have hv := fractionSplitMoment_value (p := rec.momentNumerator j) (q := rec) side z
      (factorSlope d s.band hd)
      (s.center : ℚ) (s.slope d) hzv (factorSlope_value d hd s)
      (factorBudget d b.radiusBits b.clearanceBits b.matchingBits).denominator
      (factorBudget_denominator_pos hd b.radiusBits b.clearanceBits b.matchingBits)
      (factorBudget d b.radiusBits b.clearanceBits b.matchingBits).startBits
      (factorBudget d b.radiusBits b.clearanceBits b.matchingBits).samples
      (factorBudget d b.radiusBits b.clearanceBits b.matchingBits).taylorOrder j
      ((factorBudget d b.radiusBits b.clearanceBits b.matchingBits).piPrecision + 2)
      (factorPiDepth d b.radiusBits b.clearanceBits b.matchingBits) hp' hrec
      (GaussianScaledPolynomial.momentNumerator_value rec j) (succ_le_two_pow_size _)
    unfold factorMoment
    rw [hv]
    unfold NeffPanelBudget.evaluateMoment
    rw [hrecv]
    rfl
  have hF : rationalNeffFactor k ((b.atDegree d).evaluateMoment (P.map (algebraMap ℚ
    GaussianRational)) s side) =
      factorPolynomial d b.radiusBits b.clearanceBits b.matchingBits side rec z s.band hd k :=
    factor_rationalNeffFactor_congr hmom
  rw [hF] at hEdef hmon0
  set F := factorPolynomial d b.radiusBits b.clearanceBits b.matchingBits side rec z s.band
    hd k with hFdef
  set prec := (b.atDegree d).roundPrecision with hprecdef
  have hEdeg : (roundPolynomialDyadic F prec).natDegree = k := factor_round_natDegree hmon0.1
    hmon0.2 prec
  refine ⟨factorChild F k prec, ?_, factorChild_im F k prec, factorChild_natDegree F k prec,
    ?_, ?_, ?_⟩
  · rw [factorChild_value F k prec hmon0.2.le, hEdef]
  · intro j
    rw [factorChild_re]
    split_ifs with hj
    · rw [hEdef] at hval
      have hroots : ∀ x : ℂ, (((roundPolynomialDyadic F prec).map (Rat.castHom ℝ)).map
        Complex.ofRealHom).IsRoot x →
          ‖x‖ ≤ (2 : ℝ) ^ b.radiusBits := fun x hx =>
        (hval.bounded x hx).trans (factor_nodeRadius_le hguard _)
      have hlt := factor_numerator_natAbs_lt prec b.radiusBits hval.monic hroots j
      rw [hEdeg] at hlt
      refine hlt.trans_le (Nat.pow_le_pow_right (by norm_num) ?_)
      unfold factorChildBits
      have : b.radiusBits * k ≤ b.radiusBits * d := Nat.mul_le_mul_left _ hkd
      change prec + b.radiusBits * k + k + 1 ≤ prec + b.radiusBits * d + d + 1
      omega
    · exact Nat.two_pow_pos _
  · change 2 ^ prec < 2 ^ factorChildBits d b.radiusBits b.clearanceBits b.matchingBits
    exact Nat.pow_lt_pow_right (by norm_num) (by
      unfold factorChildBits; change prec < prec + _ + d + 1; omega)
  · intro j
    have hq4 : 4 ≤ q := by omega
    have hqq : 2 ^ q < 2 ^ (2 ^ q) := Nat.pow_lt_pow_right (by norm_num) Nat.lt_two_pow_self
    have hband' : 2 * s.band + 1 < 2 ^ (2 ^ q) := by
      have : 2 * s.band + 1 < 2 ^ q := by nlinarith
      omega
    have hslope : 2 * d * (2 * d + 1) < 2 ^ (2 ^ q) := by
      have : 2 * d * (2 * d + 1) < 2 ^ q := by nlinarith
      omega
    have hbandw : s.band < 2 ^ (2 ^ q) := by omega
    have hcap : ∀ i, (factorMoments d b.radiusBits b.clearanceBits b.matchingBits side rec z
      s.band hd k i).Fits
        (factorCap d b.radiusBits b.clearanceBits b.matchingBits w) := by
      intro i
      have hp' : (rec.momentNumerator i.val).numerator.natDegree ≤ 2 * d :=
        (GaussianScaledPolynomial.momentNumerator_natDegree_le rec i.val d hrec).trans (by omega)
      exact fractionSplitMoment_fits hp' hrec (GaussianScaledPolynomial.momentNumerator_fits hrec
        hfits i.val (2 * d + 1)) hfits hzf
        (factorSlope_fits hd hband) side _ _ _ _ _ _ _
    have hwidth : newtonIntegerDeterminantBits k (factorCap d b.radiusBits b.clearanceBits
      b.matchingBits w) +
        (factorBudget d b.radiusBits b.clearanceBits b.matchingBits).roundPrecision
          ≤ factorDivisionWidth q := by
      have := factor_detBits_mono hkd (factorCap d b.radiusBits b.clearanceBits b.matchingBits w)
      unfold factorNewtonBits at hX
      omega
    exact factorSchedule_contents side s.band hd hq4 hW hkd rec hrec z (s.center : ℚ)
      (s.slope d) hzv
      (factorSlope_value d hd s) hband' hslope (by rw [hrecv]; exact havoid0)
      (fun i => neffFactorInputs (q := q) rec (b.atDegree d) P (some (z, s))
        (Fin.cast (factorSchedule_literalCount q d k b.radiusBits b.clearanceBits b.matchingBits
          side) i))
      (fun i hi => factorInputs_rec rec _ P _ i hi)
      (fun i hi => factorInputs_center rec _ P z s i hi)
      (fun i hi => factorInputs_band rec _ P z s hbandw i hi)
      (by omega) hdivide hwidth hcap (by omega) hprec j

end RelativizedClasses
