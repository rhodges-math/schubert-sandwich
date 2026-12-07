import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Chart.CapacityScale
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Augmented.ProjectionResources

/-! # Shape-only counts of final charts, root rows and sparse queries -/

namespace PolynomialSystems

open RelativizedClasses

/-- Keep enough rows for every root of every chart, including the fixed
minimum width of the root-recovery circuit. -/
abbrev freeChartRootRows (m d : ℕ) : ℕ :=
  (samplingShapeOrdinal m 1 d).size * max 3 (sampleFactorBound 1 d)

/-- Every profile row carries one sign for each derivative atom. -/
abbrev freeChartAtomSlots (m d : ℕ) : ℕ := freeChartRootRows m d * m

private theorem freeChartRootCountsWithin {m d t L : ℕ}
    (ht : 3 ≤ t) (hm : WithinExponent L m) (hd : WithinExponent L d) :
    let H := samplingDimensionExponent t L
    WithinExponent (24 * H) (samplingShapeOrdinal m 1 d).size ∧
      WithinExponent (25 * H) (freeChartRootRows m d) ∧
      WithinExponent (26 * H) (freeChartAtomSlots m d) := by
  intro H
  have hH : 2 * t + L + 4 ≤ H := Nat.le_mul_of_pos_right _ (Nat.succ_pos t)
  have hL : L ≤ H := by omega
  have hProj := (samplingProjection_resourceBounds (n := 1) ht hm hd hd).1
  have hChart : WithinExponent (24 * H) (samplingShapeOrdinal m 1 d).size :=
    hProj.narrow (Nat.le_mul_of_pos_right _ (by
      change 0 < sampleFactorBound 1 d + 1 + _
      omega))
  have hF := (projectionDimension_exponent (n := 1) ht hd).1
  have h3 : WithinExponent H 3 := (WithinExponent.self H).narrow (by omega)
  have hSlots : WithinExponent H (max 3 (sampleFactorBound 1 d)) := max_le h3 hF
  have hRows : WithinExponent (25 * H) (freeChartRootRows m d) := (hChart.mul hSlots).mono
    (by omega)
  exact ⟨hChart, hRows, (hRows.mul (hm.mono hL)).mono (by omega)⟩

private theorem freeChartQueryWithin {m d t L : ℕ}
    (ht : 3 ≤ t) (hm : WithinExponent L m) (hd : WithinExponent L d) :
    let H := samplingDimensionExponent t L
    WithinExponent (4 * H ^ 2) (sparseSturmQueryCount (sparseProjectionTestCount m 1 d)
      (sampleFactorBound 1 d)) := by
  intro H
  have hH : 2 * t + L + 4 ≤ H := Nat.le_mul_of_pos_right _ (Nat.succ_pos t)
  have hL : L ≤ H := by omega
  have hF : WithinExponent H (sampleFactorBound 1 d) := (projectionDimension_exponent (n :=
    1) ht hd).1
  have hTests : WithinExponent (H + 3) (sparseProjectionTestCount m 1 d) := by
    change WithinExponent (H + 3) (samplingSparseTestOrdinal m 1 d).size
    rw [samplingSparseTestOrdinal_size]
    exact (hF.succ.add ((hm.mono hL).succ.succ)).mono (by omega)
  have hFactor : (H + 3 + 2) * (2 * max 1 H) ≤ 4 * H ^ 2 := by
    rw [max_eq_right (by omega : 1 ≤ H)]
    calc
      _ ≤ (2 * H) * (2 * H) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  exact (sparseSturmQueryCount_le hTests hF).mono hFactor

private theorem freeChartQueryExponent_le {t A : ℕ} (ht : 3 ≤ t) (hA : 1 ≤ A) :
    4 * samplingDimensionExponent t (t ^ A + 2) ^ 2 ≤ t ^ (2 * A + 39) := by
  let H := samplingDimensionExponent t (t ^ A + 2)
  have htPos : 0 < t := by omega
  have htA : t ≤ t ^ A := by simpa only [pow_one] using Nat.pow_le_pow_right htPos hA
  have hH : H ≤ 10 * t ^ (A + 1) := by
    calc
      _ ≤ (5 * t ^ A) * (2 * t) := by
        change (2 * t + (t ^ A + 2) + 4) * (t + 1) ≤ _
        exact Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by rw [pow_succ]; ring
  calc
    4 * H ^ 2 ≤ 4 * (10 * t ^ (A + 1)) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hH 2)
    _ = 400 * t ^ ((A + 1) * 2) := by rw [mul_pow, pow_mul]; ring
    _ ≤ t ^ 6 * t ^ ((A + 1) * 2) :=
      Nat.mul_le_mul_right _ ((by decide : 400 ≤ 3 ^ 6).trans (Nat.pow_le_pow_left ht 6))
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right htPos (by omega)

/-- The shape-only growth exponent controls every generated final output
slot, including all sparse queries used to recover root profiles. -/
theorem renegarFreeChart_count_budget (limit stage : ℕ) (shape : RealQEShape) (within : stage
    ≤ limit) :
    let p := renegarAugmentedParameters (limit + 1) shape stage
    let d := p.evenDegree
    let m := p.freeChartTestCount
    let E := renegarAugmentedProjectionExponent (limit + 1) shape
    WithinExponent E (samplingShapeOrdinal m 1 d).size ∧
      WithinExponent E (freeChartRootRows m d) ∧
      WithinExponent E (freeChartAtomSlots m d) ∧
      WithinExponent E p.degree ∧
      WithinExponent E (sparseSturmQueryCount (sparseProjectionTestCount m 1 d) (sampleFactorBound
        1 d)) := by
  intro p d m E
  let t := renegarBlockScale shape
  let L := freeChartShapeSize t stage
  let H := samplingDimensionExponent t L
  obtain ⟨ht, hm, hd, hD, _, _, hE, _, _, _⟩ := renegarFreeChart_shape_budget limit stage
    shape within
  obtain ⟨hChart, hRows, hAtoms⟩ := freeChartRootCountsWithin ht hm hd
  have hLinear : 26 * H ≤ E := by
    apply LE.le.trans _ hE
    rw [Nat.mul_add, Nat.mul_one]
    exact (Nat.mul_le_mul_right _ (by decide)).trans (Nat.le_add_right _ _)
  have hL : L ≤ H := by
    have hH : 2 * t + L + 4 ≤ H := Nat.le_mul_of_pos_right _ (Nat.succ_pos t)
    omega
  have hD' : L ≤ E := hL.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 26)).trans hLinear)
  let A := renegarAugmentedPower (stage + 1)
  have hA : 1 ≤ A := by
    have h := Nat.two_pow_pos (stage + 1)
    unfold A renegarAugmentedPower
    omega
  have hPow : renegarAugmentedPower (stage + 2) ≤ renegarAugmentedPower (limit + 2) := by
    unfold renegarAugmentedPower
    exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.add_le_add_right within 2))) _
  have hLarge : 4 * H ^ 2 ≤ E := by
    apply (freeChartQueryExponent_le ht hA).trans
    rw [← renegarAugmentedPower_succ (stage + 1)]
    exact Nat.pow_le_pow_right (by omega) hPow
  exact ⟨hChart.mono ((Nat.mul_le_mul_right _ (by decide)).trans hLinear),
    hRows.mono ((Nat.mul_le_mul_right _ (by decide)).trans hLinear),
    hAtoms.mono hLinear, hD.mono hD', (freeChartQueryWithin ht hm hd).mono hLarge⟩

/-- The enumerated chart rows, the sparse query bank, and the packed signs
all fit in the common physical address word. -/
theorem renegarFreeChart_counts_fit_word (limit stage : ℕ) (shape : RealQEShape) (within : stage
    ≤ limit) :
    let p := renegarAugmentedParameters (limit + 1) shape stage
    let d := p.evenDegree
    let m := p.freeChartTestCount
    let q := renegarSturmWordExponent (limit + 1) shape
    freeChartRootRows m d ≤ 2 ^ q ∧ freeChartRootRows m d * (1 + 2 * m) ≤ 2 ^ q ∧
      sparseSturmQueryCount (sparseProjectionTestCount m 1 d) (sampleFactorBound 1 d) ≤ 2 ^ q := by
  intro p d m q
  let E := renegarAugmentedProjectionExponent (limit + 1) shape
  let a := renegarSturmAddressBudget (limit + 1) shape
  let V := renegarSturmInputWeightSize (limit + 1) shape
  let R := freeChartRootRows m d
  obtain ⟨_, hRows, hAtoms, _, hQ⟩ := renegarFreeChart_count_budget limit stage shape within
  have hEa : E ≤ a := (Nat.le_add_left E V).trans (Nat.le_add_right _ _)
  have hEq : E + 2 ≤ q := by
    change E + 2 ≤ 6 * a + 9
    omega
  have hThree : WithinExponent 2 3 := by decide
  have hPacked : R * (1 + 2 * m) ≤ 3 * 2 ^ E := by
    change R ≤ 2 ^ E at hRows
    change R * m ≤ 2 ^ E at hAtoms
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm R 2 m]
    calc
      _ ≤ 2 ^ E + 2 * 2 ^ E := Nat.add_le_add hRows (Nat.mul_le_mul_left 2 hAtoms)
      _ = _ := by ring
  have hPacked' : WithinExponent (E + 2) (R * (1 + 2 * m)) :=
    ((hThree.mul (show WithinExponent E (2 ^ E) from le_rfl)).narrow hPacked).mono (by omega)
  exact ⟨hRows.mono (by omega), hPacked'.mono hEq, hQ.mono (by omega)⟩

end PolynomialSystems
