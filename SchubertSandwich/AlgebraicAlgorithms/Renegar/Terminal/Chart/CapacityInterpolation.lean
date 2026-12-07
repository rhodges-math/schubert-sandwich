import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Chart.CapacityScale

/-! # The final chart and all interpolation and signed readout registers -/

namespace PolynomialSystems

open RelativizedClasses

/-- Degree, word and Sturm precision of the one-variable derivative charts. -/
structure FreeChartCapacity (m D d t L W base q a : ℕ) : Prop where
  degrees : SamplingChartDegreeBounds 1 d D base
  word : SamplingChartWordBounds 1 0 m d t L W base q
  sturm : SturmColumnPrecisionBounds q base 0 (2 ^ samplingTarskiAddressExponent 1 d)
    (samplingSturmInputDegree 1 d D) (samplingSturmInputWeight t L W) a
  derivativeDegree : D + 1 ≤ 2 ^ q
  derivativeWord : W + 1 < 2 ^ q
  moment : 6 * m + 3 ≤ 2 ^ q

/-- The last one-variable chart needs no new arithmetic radix beyond the
common parameters with one extra stage. -/
theorem renegarFreeChart_capacity (limit stage : ℕ) (shape : RealQEShape) (within : stage ≤ limit) :
    let t := renegarBlockScale shape
    let L := freeChartShapeSize t stage
    let p := renegarAugmentedParameters (limit + 1) shape stage
    let base := renegarSturmRadix (limit + 1) shape
    let q := renegarSturmWordExponent (limit + 1) shape
    let a := renegarSturmAddressBudget (limit + 1) shape
    FreeChartCapacity p.freeChartTestCount p.degree p.evenDegree t L
      (freeChartWeight p.weight p.degree) base q a := by
  intro t L p base q a
  obtain ⟨ht, hm, hd, hD, _, hW, _, hBase, hAddress, hGrid⟩ :=
    renegarFreeChart_shape_budget limit stage shape within
  have hq : 6 * a + 9 ≤ q := le_rfl
  have hDegrees := samplingChartDegreeBounds_of_shape (n := 1) ht hd hD hBase
  have hWord : SamplingChartWordBounds 1 0 p.freeChartTestCount p.evenDegree t L
      (freeChartWeight p.weight p.degree) base q :=
    samplingChartWordBounds_of_shape hDegrees.radix ht hm hd hW hAddress hGrid hq
  have hb : 0 < base := Nat.zero_lt_of_lt hDegrees.radix
  have hSmall : WithinExponent a (base ^ (0 + 1)) :=
    hGrid.narrow (Nat.pow_le_pow_right hb (by decide))
  have hSturm := samplingSturmColumn_precision (vars := 0) (n := 1)
    ht hm hd hD hW hBase hAddress hSmall hq
  have hD1 : p.degree + 1 ≤ p.evenDegree + 1 :=
    Nat.add_le_add_right (p.degree_le_evenDegree_sub_one.trans (Nat.sub_le _ _)) 1
  have hFit : p.degree + 1 ≤ 2 ^ q :=
    hD1.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 1 + 1)).trans
      ((Nat.le_succ _).trans hWord.chartFactors))
  have ha : renegarSturmInputWeightSize (limit + 1) shape ≤ a :=
    (Nat.le_add_right _ (renegarAugmentedProjectionExponent (limit + 1) shape)).trans
      (Nat.le_add_right _ _)
  have hW' := sturmArithmeticAddress_lt (hW.mono ha) hq
  let H := samplingDimensionExponent t L
  have hH : L + 4 ≤ H :=
    (Nat.add_le_add_right (Nat.le_add_left L (2 * t)) 4).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos t))
  have hHA : H ≤ a :=
    ((Nat.le_succ H).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 512))).trans
      ((Nat.le_add_left _ _).trans hAddress)
  have hBudget : L + 4 ≤ q := (hH.trans hHA).trans (by omega)
  have hm' : WithinExponent L p.freeChartTestCount := hm
  have hMoment : WithinExponent (L + 4) (6 * p.freeChartTestCount + 3) := by
    have h := ((show WithinExponent 3 6 by decide).mul hm').add (show WithinExponent 2 3 by decide)
    apply h.mono
    omega
  exact ⟨hDegrees, hWord, hSturm, hFit, (Nat.lt_succ_self _).trans hW', hMoment.mono hBudget⟩

/-- A described terminal state meets the chosen free chart degree, interpolation and word bounds. -/
theorem renegarFreeChart_capacity_describes (limit stage : ℕ) (shape : RealQEShape) (within
    : stage ≤ limit)
    (S : BlockState []) (description : (renegarAugmentedParameters (limit + 1) shape
      stage).Describes S) :
    let t := renegarBlockScale shape
    let L := freeChartShapeSize t stage
    let p := renegarAugmentedParameters (limit + 1) shape stage
    let base := renegarSturmRadix (limit + 1) shape
    let q := renegarSturmWordExponent (limit + 1) shape
    let a := renegarSturmAddressBudget (limit + 1) shape
    FreeChartCapacity (S.tests * (p.degree + 1)) p.degree p.evenDegree t L
      (freeChartWeight p.weight p.degree) base q a := by
  intro t L p base q a
  rw [← description.tests_eq]
  exact renegarFreeChart_capacity limit stage shape within

/-- Every derivative coefficient can be interpreted as a signed integer
at the selected physical word length. -/
theorem BlockState.freeChartDerivative_signedFits (S : BlockState []) {m D d t L W base q a : ℕ}
    (hD : ∀ i, (S.polynomial i).totalDegree ≤ D) (hW : S.FitsWeight W)
    (capacity : FreeChartCapacity m D d t L (freeChartWeight W D) base q a)
    (i : Fin (S.tests * (D + 1))) (j : ℕ) :
    signedWordFits (2 ^ q) ((S.freeProjectionDerivatives D i).coeff j) := by
  apply signedWordFits_of_abs_le capacity.derivativeWord
  rw [← Int.natCast_natAbs]
  exact_mod_cast (intMagnitudeMeasure.polyWeight_coeff_le _ j).trans
    (S.freeProjectionDerivatives_weight_le hD hW i)

end PolynomialSystems
