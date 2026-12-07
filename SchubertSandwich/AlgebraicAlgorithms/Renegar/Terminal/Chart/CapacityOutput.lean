import SchubertSandwich.AlgebraicAlgorithms.Renegar.Terminal.Chart.CapacityCounts

/-! # Output bounds use the atom coefficients and a geometry-only factor -/

namespace PolynomialSystems

open Polynomial

/-- One more fixed power separates the eventual output factor from the
coefficient-width-dependent word exponent. -/
abbrev freeChartOutputPower (limit : ℕ) : ℕ := renegarAugmentedPower (limit + 3)

/-- Bound the output rows, atom slots, degrees and coefficient width growth by geometry. -/
abbrev freeChartOutputFactor (limit : ℕ) (shape : RealQEShape) : ℕ :=
  2 ^ (renegarBlockScale shape ^ freeChartOutputPower limit)

/-- The same geometry-only factor bounds rows, atom slots, degrees and the
increase in coefficient width. -/
theorem renegarFreeChart_output_budget (limit stage : ℕ) (shape : RealQEShape) (within : stage
    ≤ limit) :
    let p := renegarAugmentedParameters (limit + 1) shape stage
    let F := freeChartOutputFactor limit shape
    freeChartRootRows p.freeChartTestCount p.evenDegree ≤ F ∧
      freeChartAtomSlots p.freeChartTestCount p.evenDegree ≤ F ∧ p.degree ≤ F ∧
      freeChartWeight p.weight p.degree + 1 ≤ (shape.coefficientWidth + 1) * F := by
  intro p F
  let t := renegarBlockScale shape
  let k := renegarAugmentedPower (limit + 2)
  let E := renegarAugmentedProjectionExponent (limit + 1) shape
  let A := freeChartOutputPower limit
  let start := (renegarInitialBlockParameters shape).weight + 1
  obtain ⟨hScale, _, _, _, hW, _, _, _, _, _⟩ := renegarFreeChart_shape_budget limit stage
    shape within
  obtain ⟨_, hRows, hAtoms, hD, _⟩ := renegarFreeChart_count_budget limit stage shape within
  have ht : 3 ≤ t := hScale
  have htPos : 0 < t := by omega
  have heq : A = 2 * k + 39 := renegarAugmentedPower_succ (limit + 2)
  have hEH : E ≤ t ^ A := by
    change t ^ k ≤ t ^ A
    exact Nat.pow_le_pow_right htPos (by omega)
  have hkStage : limit + 1 ≤ k := by
    have hsmall : limit + 1 ≤ 2 ^ (limit + 2) := by
      exact (Nat.lt_two_pow_self (n := limit + 1)).le.trans (Nat.pow_le_pow_right (by decide)
        (by omega))
    have hpos : 1 ≤ 2 ^ (limit + 2) := Nat.two_pow_pos _
    unfold k renegarAugmentedPower
    omega
  have hkTwo : 2 ≤ k := by
    have hfour : (2 : ℕ) ^ 2 ≤ 2 ^ (limit + 2) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
    have h4 : (2 : ℕ) ^ 2 = 4 := rfl
    unfold k renegarAugmentedPower
    omega
  have hStage : stage + 1 ≤ E :=
    ((Nat.succ_le_succ within).trans hkStage).trans
      ((Nat.lt_two_pow_self (n := k)).le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ t) k))
  have hGeom : t * t ≤ E := by
    rw [← pow_two]
    exact Nat.pow_le_pow_right htPos hkTwo
  have hEPos : 1 ≤ E := Nat.pow_pos htPos
  have hMargin : t * t + 1 + (stage + 1) * (E + 1) ≤ t ^ A := by
    calc
      _ ≤ (E + 1) + E * (E + 1) :=
        Nat.add_le_add (Nat.add_le_add_right hGeom _) (Nat.mul_le_mul_right _ hStage)
      _ = (E + 1) ^ 2 := by ring
      _ ≤ (2 * E) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ = 4 * E ^ 2 := by rw [mul_pow, show (2 : ℕ) ^ 2 = 4 by rfl]
      _ ≤ t ^ 39 * E ^ 2 :=
        Nat.mul_le_mul_right _ ((by decide : 4 ≤ 3 ^ 39).trans (Nat.pow_le_pow_left ht 39))
      _ = t ^ A := by
        change t ^ 39 * (t ^ k) ^ 2 = t ^ A
        rw [heq, ← pow_mul, ← pow_add]
        congr 1
        omega
  have hStart : start ≤ (shape.coefficientWidth + 1) * 2 ^ (t * t + 1) := by
    calc
      _ ≤ (shape.coefficientWidth + 1) * (t * t + 1) := by
        change shape.coefficientWidth + t * t + 1 ≤ _
        let U := shape.coefficientWidth
        calc
          U + t * t + 1 = t * t + (U + 1) := by omega
          _ ≤ (U + 1) * (t * t) + (U + 1) :=
            Nat.add_le_add_right (Nat.le_mul_of_pos_left (t * t) (Nat.succ_pos U)) _
          _ = _ := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ _ := Nat.mul_le_mul_left _ (WithinExponent.self _)
  have hWeight : freeChartWeight p.weight p.degree + 1 ≤ (shape.coefficientWidth + 1) * F := by
    calc
      _ ≤ start * 2 ^ ((stage + 1) * (E + 1)) := hW
      _ ≤ ((shape.coefficientWidth + 1) * 2 ^ (t * t + 1)) * 2 ^ ((stage + 1) * (E + 1)) :=
        Nat.mul_le_mul_right _ hStart
      _ = (shape.coefficientWidth + 1) * 2 ^ (t * t + 1 + (stage + 1) * (E + 1)) := by
        rw [Nat.mul_assoc, ← pow_add]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hMargin)
  exact ⟨hRows.mono hEH, hAtoms.mono hEH, hD.mono hEH, hWeight⟩

/-- Compacting the accepted final chart profiles gives the DNF
output bounds with the same factor as the physical output port. -/
theorem BlockState.freeChartOutput_bounds (limit stage : ℕ) (shape : RealQEShape) (within
    : stage ≤ limit)
    (S : BlockState []) (description : (renegarAugmentedParameters (limit + 1) shape
      stage).Describes S)
    (rows : List (Fin (S.tests * ((renegarAugmentedParameters (limit + 1) shape stage).degree +
      1)) → SignType))
    (hRows : rows.length ≤ freeChartRootRows
      (S.tests * ((renegarAugmentedParameters (limit + 1) shape stage).degree + 1))
      (renegarAugmentedParameters (limit + 1) shape stage).evenDegree) :
    RenegarOutputBounds
      (indexedSignDNF (S.freeProjectionDerivatives (renegarAugmentedParameters (limit + 1) shape
        stage).degree) rows)
      (freeChartOutputFactor limit shape) shape.coefficientWidth := by
  let p := renegarAugmentedParameters (limit + 1) shape stage
  let tests := S.tests * (p.degree + 1)
  have hTests : p.freeChartTestCount = tests := by
    change p.tests * (p.degree + 1) = S.tests * (p.degree + 1)
    rw [description.tests_eq]
  obtain ⟨hR, hA, hD, hW⟩ := renegarFreeChart_output_budget limit stage shape within
  change freeChartRootRows p.freeChartTestCount p.evenDegree ≤ _ at hR
  change freeChartAtomSlots p.freeChartTestCount p.evenDegree ≤ _ at hA
  rw [hTests] at hR hA
  let P := S.freeProjectionDerivatives p.degree
  have hs := indexedSignDNF_size P rows
  refine ⟨hs.1.le.trans (hRows.trans hR), hs.2.le.trans ((Nat.mul_le_mul_right _ hRows).trans hA),
    ?_⟩
  intro atom ha
  obtain ⟨clause, hc, ha⟩ := List.mem_flatten.mp ha
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp (show clause ∈ rows.map (indexedSignClause P) from hc)
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (show atom ∈ List.ofFn _ from ha)
  exact ⟨(S.freeProjectionDerivatives_degree_le description.degree_le j).trans hD, fun i =>
    (S.freeDerivative_coeffWidth_le description.degree_le description.weight j i).trans hW⟩

end PolynomialSystems
