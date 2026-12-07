import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.UniformChart
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Recovery.Capacity

/-! # The chart circuit chooses all of its compact widths from the degree and test caps -/

namespace RelativizedClasses

open Complexity PolynomialSystems

/-- Reserve the larger of three slots and the chart factor bound. -/
abbrev recoveryChartSlots (n d : ℕ) : ℕ := max 3 (sampleFactorBound n d)

/-- Use the binary length of the chart slot count as its recovery height bound. -/
abbrev recoveryChartBound (n d : ℕ) : ℕ := (recoveryChartSlots n d).size

/-- The arithmetic word size is independent of the polynomial degree tags. -/
abbrev recoveryChartWordExponent (n d : ℕ) : ℕ :=
  recoveryWordExponent (recoveryChartSlots n d) (recoveryChartBound n d)

/-- The default recovery word has room for the leaf count and its signed arithmetic bound. -/
theorem recoveryChartLeaf_fits (n d : ℕ) :
    let bound := recoveryChartBound n d
    let q := recoveryChartWordExponent n d
    3 + 1 ≤ 2 ^ q ∧ (3 + bound) * 3 + 1 < 2 ^ q := by
  intro bound q
  let slots := recoveryChartSlots n d
  have h : 3 ≤ slots * slots :=
    (le_max_left 3 _).trans (Nat.le_mul_of_pos_right _ ((by decide : 0 < 3).trans_le
      (le_max_left _ _)))
  obtain ⟨hSquare, hBits, _⟩ := recoveryWordExponent_fits slots bound
  exact ⟨(Nat.add_le_add_right h 1).trans hSquare,
    (Nat.add_le_add_right (Nat.mul_le_mul (Nat.add_le_add_right h bound) h) 1).trans_lt hBits⟩

/-- The height is the binary length of the derivative-first test count. -/
noncomputable def recoveryAugmentedChart (S : LayerSchedule) (m n d rowStart chart : ℕ)
    : LayerSchedule :=
  let tests := sparseProjectionTestCount m n d
  let q := recoveryChartWordExponent n d
  let t := augmentedSturmChartQueryExponent m n d
  let c := (2 * tests).size
  let levels := tests.size
  let slots := recoveryChartSlots n d
  augmentedSparseRecoveryChart S m n d q t c levels slots rowStart chart

end RelativizedClasses
