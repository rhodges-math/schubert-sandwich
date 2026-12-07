import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.AugmentedChart.CapacityFlatten
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Charts.FeasibilityRows
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.Schedule.Meaning
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.Schedule.Magnitude
import SchubertSandwich.PolynomialSystems.Elimination.SamplingMagnitudeExponent

/-! # Degree and height of the sampling stationarity circuit -/

namespace PolynomialSystems

open RelativizedClasses MvPolynomial
open scoped Classical

private abbrev Flat (n : ℕ) := MvPolynomial (Fin n) ℤ

/-- The padded stationarity polynomial and the outer perturbation use this spatial degree. -/
abbrev samplingGradientDegree (n d : ℕ) : ℕ := 2 * d * (1 + (n + 1))

/-- Flattened rows have one additional inner variable. -/
abbrev samplingFlatStationarityDegree (n d : ℕ) : ℕ := (n + 2) * (2 * (d + 1))

/-- The matrix is the logical row sequence after flattening the inner variable. -/
noncomputable abbrev samplingStationarityRows {n b m d : ℕ}
    (g : Fin m → MvPolynomial (Fin n) (Flat b)) (s : SamplingShape m n d) :=
  flatStationarityRow (samplingObjectiveLine (K := Flat b) n d m) (samplingFeasibilityLine (d
    := d) g) s.rows

private theorem spatialMoment_weight_le {n k m : ℕ} (h : n ≤ k) (d : ℕ)
    (j : Option (LiftedSignTest (Fin m))) :
    (intMagnitudeMeasure.mvCoefficients (Fin (k + 1))).weight
      (spatialMomentConstraint h d (samplingRowValue j : ℤ)) ≤ 1 + (n + 1) * (6 * m + 3) ^
        (n + 1) := by
  unfold spatialMomentConstraint
  exact (intMagnitudeMeasure.mvWeight_rename_le _ _).trans
    (diagonalMomentConstraint_weight_le intMagnitudeMeasure _ _ _ (by omega)
      ((intMagnitudeMeasure.weight_natCast_le _).trans (samplingRowValue_le j)))

private theorem samplingDeformation_weight_le {n k m d W : ℕ} (h : n ≤ k)
    (g : Fin m → Flat k) (s : SamplingShape m n d)
    (hg : ∀ i, (intMagnitudeMeasure.mvCoefficients (Fin k)).weight (g i) ≤ 2 ^ W) (i : Fin
      (n + 1)) :
    (intMagnitudeMeasure.mvCoefficients (Fin (k + 2))).weight (samplingDeformationPolynomial
      h g s i) ≤
      samplingLineWeight m n (2 ^ W) := by
  let D := intMagnitudeMeasure.mvCoefficients (Fin (k + 1))
  have hLift : D.weight (samplingLiftActivePolynomial g s i) ≤ 2 ^ W + 1 := by
    unfold samplingLiftActivePolynomial
    split
    · cases e : s.rows i with
      | none =>
        rw [Option.elim, D.weight_zero]
        exact Nat.zero_le _
      | some j =>
        exact finiteLiftedSignTest_weight_le intMagnitudeMeasure g _ (Nat.two_pow_pos _) hg j
    · rw [D.weight_zero]
      exact Nat.zero_le _
  unfold samplingDeformationPolynomial
  split
  · exact (flatPolynomialLine_weight_le _ _).trans
      (Nat.add_le_add (Nat.mul_le_mul_left _ hLift) (spatialMoment_weight_le h d (s.rows i)))
  · rw [(intMagnitudeMeasure.mvCoefficients (Fin (k + 2))).weight_zero]
    exact Nat.zero_le _

/-- The exact split-input rows obey one degree and one coefficient-weight bound. -/
theorem samplingStationarityRows_bounds {n b m d w W : ℕ}
    (e : Fin w ≃ Fin n ⊕ Fin b) (g : Fin m → Flat w) (s : SamplingShape m n d)
    (hd : 1 < d) (hD : ∀ j, (g j).totalDegree ≤ d - 1)
    (hW : ∀ j, (intMagnitudeMeasure.mvCoefficients (Fin w)).weight (g j) ≤ 2 ^ W) :
    let G := fun j => splitBlockPolynomial e (g j)
    let R := samplingStationarityRows G s
    (∀ i, (R i).totalDegree ≤ d + 1) ∧
      (∀ i, (intMagnitudeMeasure.mvCoefficients (Fin (n + 1 + b + 1))).weight (R i) ≤
        samplingLineWeight m n (2 ^ W)) := by
  intro G R
  let F := samplingFiberPolynomial e g
  let hSpatial : n ≤ n + b := Nat.le_add_right _ _
  have hFD (i : Fin m) : (F i).totalDegree ≤ d - 1 := (totalDegree_rename_le _ _).trans (hD i)
  have hFW (i : Fin m) : (intMagnitudeMeasure.mvCoefficients (Fin (n + b))).weight (F i) ≤ 2 ^ W :=
    (intMagnitudeMeasure.mvWeight_rename_le _ _).trans (hW i)
  constructor
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change (samplingStationarityRows G s 0).totalDegree ≤ _
      rw [samplingStationarityRows, flatSamplingObjectiveRow e g s]
      exact (totalDegree_rename_le _ _).trans ((totalDegree_rename_le _ _).trans
        ((spatialMomentConstraint_degree_le hSpatial d 1).trans (Nat.le_succ d)))
    · change (samplingStationarityRows G s j.succ).totalDegree ≤ _
      rw [samplingStationarityRows, flatSamplingFeasibilityRow e g s j]
      have h := samplingDeformationPolynomial_degree_le hSpatial F s hFD j
      rw [Nat.sub_add_cancel (by omega : 1 ≤ d), max_self] at h
      exact (totalDegree_rename_le _ _).trans h
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · change (intMagnitudeMeasure.mvCoefficients _).weight (samplingStationarityRows G s 0) ≤ _
      rw [samplingStationarityRows, flatSamplingObjectiveRow e g s]
      exact (intMagnitudeMeasure.mvWeight_rename_le _ _).trans
        ((intMagnitudeMeasure.mvWeight_rename_le _ _).trans
          ((spatialMoment_weight_le (m := m) hSpatial d none).trans (Nat.le_add_left _ _)))
    · change (intMagnitudeMeasure.mvCoefficients _).weight (samplingStationarityRows G s j.succ) ≤ _
      rw [samplingStationarityRows, flatSamplingFeasibilityRow e g s j]
      exact (intMagnitudeMeasure.mvWeight_rename_le _ _).trans (samplingDeformation_weight_le
        hSpatial F s hFW j)

/-- Logarithmic coefficient weight of a flattened sampling row. -/
abbrev samplingStationarityRowBits (n t L W : ℕ) : ℕ :=
  (W + 1) * samplingLineHeightFactor n t L

/-- The stationary line's weight fits the reserved row-bit exponent under the dimension and
polynomial-count bounds. -/
theorem samplingLineBits_le {m n t L W : ℕ} (hn : n + 2 ≤ t) (hm : WithinExponent L m) :
    WithinExponent (samplingStationarityRowBits n t L W) (samplingLineWeight m n (2 ^ W)) := by
  have hTwo : ScaledExponent W 1 2 := ScaledExponent.ofWithin le_rfl
  have hInput : ScaledExponent W 1 (2 ^ W) := Nat.pow_le_pow_right (by decide) (by omega)
  have hn' : WithinExponent t (n + 1) := (WithinExponent.self t).narrow (by omega)
  have hRows : WithinExponent (L + 4) (6 * m + 3) := by
    have h := ((show WithinExponent 3 6 by decide).mul hm).add (show WithinExponent 2 3 by decide)
    exact h.mono (by omega)
  have hMoment := (hn'.mul (hRows.pow (n + 1))).succ
  have hMag : WithinExponent (t + (L + 4) * (n + 1) + 1) (1 + (n + 1) * (6 * m + 3) ^ (n + 1)) := by
    simpa only [Nat.add_comm 1] using hMoment
  exact (hTwo.mul hInput.succ).add (ScaledExponent.ofWithin hMag)

/-- The padded Gram determinant's exponent, before evaluating on the radix grid. -/
abbrev samplingStationarityGramBits (n d rowBits : ℕ) : ℕ :=
  (n + 2) * (n + 2) + ((n + 1) + ((d + 1 + rowBits) + (d + 1 + rowBits)) + 1) * (n + 2)

/-- The addition of the squared feasibility rows has its own weight budget. -/
abbrev samplingFlatStationarityBits (n d rowBits : ℕ) : ℕ :=
  max (samplingStationarityGramBits n d rowBits) (n + 1 + rowBits + rowBits) + 1

/-- The same degree and weight control the nested stationarity polynomial's flat port. -/
theorem samplingFlatStationarity_bounds {n b m d bits : ℕ}
    (g : Fin m → MvPolynomial (Fin n) (Flat b)) (s : SamplingShape m n d)
    (hD : ∀ i, (samplingStationarityRows g s i).totalDegree ≤ d + 1)
    (hW : ∀ i, WithinExponent bits
      ((intMagnitudeMeasure.mvCoefficients (Fin (n + 1 + b + 1))).weight (samplingStationarityRows
        g s i))) :
    let P := flattenStationarity (n + 1) b (samplingPaddedStationarity g s)
    P.totalDegree ≤ samplingFlatStationarityDegree n d ∧ WithinExponent
      (samplingFlatStationarityBits n d bits)
      ((intMagnitudeMeasure.mvCoefficients (Fin (n + 1 + b + 1))).weight P) := by
  intro P
  let hSpatial : 1 + (n + 1) ≤ n + 1 + b + 1 := by omega
  let R := samplingStationarityRows g s
  let active := stationaritySlotActive s.rows
  let A := stationarityRowsGram 1 hSpatial active R
  let D := intMagnitudeMeasure.mvCoefficients (Fin (n + 1 + b + 1))
  have he : P = stationarityRowsPolynomial 1 hSpatial active R :=
    (stationarityRowsPolynomial_matches hSpatial _ _ s.rows).symm
  have hGram : WithinExponent (samplingStationarityGramBits n d bits) (D.weight A.det) :=
    stationarityRowsGram_det_weight_le hSpatial active R hD hW
  have hSum : WithinExponent (n + 1 + bits + bits) (D.weight (stationarityRowsSquares R)) := by
    have hBound : D.weight (stationarityRowsSquares R) ≤ (n + 1) * 2 ^ (bits + bits) := by
      unfold stationarityRowsSquares
      apply (D.weight_sum_le _ _).trans
      calc
        _ ≤ ∑ _ : Fin (n + 1), 2 ^ (bits + bits) := by
          apply Finset.sum_le_sum
          intro j _
          exact ((hW j.succ).mul (hW j.succ)).narrow (by rw [pow_two]; exact D.weight_mul _ _)
        _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_id]
    have hExpr := (WithinExponent.self (n + 1)).mul (show WithinExponent (bits + bits) (2 ^
      (bits + bits)) from le_rfl)
    exact (hExpr.narrow hBound).mono (by omega)
  rw [he]
  exact ⟨stationarityRowsPolynomial_degree_le hSpatial active R hD, (hGram.add hSum).narrow
    (D.weight_add _ _)⟩

/-- The padded stationarity polynomial has total degree at most the sampling gradient degree
bound. -/
theorem samplingPaddedStationarity_degree_le {n b m d : ℕ}
    (g : Fin m → MvPolynomial (Fin n) (Flat b)) (s : SamplingShape m n d)
    (hd : 1 < d) (hg : ∀ i, (g i).totalDegree ≤ d - 1) :
    (samplingPaddedStationarity g s).totalDegree ≤ samplingGradientDegree n d := by
  let a : Option (LiftedSignTest (Fin m)) → Flat b := fun j => samplingRowValue j
  let f : MvPolynomial (Fin (n + 1)) (Flat b) := diagonalMomentConstraint d (a none)
  let G := finiteLiftedSignTest g
  let S := addressedActiveSet s.rows
  have hG (i : LiftedSignTest (Fin m)) : (G i).totalDegree ≤ d :=
    (finiteLiftedSignTest_degree_le g hg i).trans_eq (Nat.sub_add_cancel (by omega : 1 ≤ d))
  have hRows (i : LiftedSignTest (Fin m)) :
      (polynomialLine (G i) (diagonalMomentConstraint d (a (some i)))).totalDegree ≤ d :=
    polynomialLine_totalDegree_le _ _ d (hG i) (diagonalMomentConstraint_degree_le _ _)
  have hFD : (map Polynomial.C f).totalDegree ≤ d :=
    (totalDegree_map_le Polynomial.C f).trans (diagonalMomentConstraint_degree_le _ _)
  rw [samplingPaddedStationarity_eq]
  have h := stationarityPolynomial_totalDegree_le (map Polynomial.C f)
    (fun i => polynomialLine (G i) (diagonalMomentConstraint d (a (some i)))) S d hFD
      (fun i _ => hRows i)
  have hs : S.card ≤ n + 1 := addressedActiveSet_card_le s.rows
  exact h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hs 1))

end PolynomialSystems
