import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.AugmentedRecurrence
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Augmented.ProjectionResources

/-! # Growth of counts and degrees under the static augmented recurrence -/

namespace PolynomialSystems

open WithinExponent

private theorem samplingAugmentedBudget_le {s a : ℕ} (hs : 3 ≤ s) (ha : 1 ≤ a) :
    let H := (2 * s + (s ^ a + 2) + 4) * (s + 1)
    512 * (24 * H + 2) ^ 2 ≤ s ^ (2 * a + 39) ∧
      samplingAugmentedWeightExponent s (s ^ a + 2) ≤ s ^ (2 * a + 39) := by
  intro H
  have hsa : s ≤ s ^ a := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < s) ha
  have hH : H ≤ 10 * s ^ (a + 1) := by
    calc
      _ ≤ (5 * s ^ a) * (2 * s) := Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by rw [pow_succ]; ring
  have hpos : 1 ≤ s ^ (a + 1) := Nat.pow_pos (by omega)
  have hA : 24 * H + 2 ≤ 242 * s ^ (a + 1) := by omega
  constructor
  · calc
      512 * (24 * H + 2) ^ 2 ≤ 512 * (242 * s ^ (a + 1)) ^ 2 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hA 2)
      _ = (512 * 242 ^ 2) * s ^ ((a + 1) * 2) := by rw [mul_pow, pow_mul]; ring
      _ ≤ s ^ 16 * s ^ ((a + 1) * 2) :=
        Nat.mul_le_mul_right _ ((by decide : 512 * 242 ^ 2 ≤ 3 ^ 16).trans (Nat.pow_le_pow_left
          hs 16))
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  · change 512 * (H + 1) ≤ _
    calc
      _ ≤ 5632 * s ^ (a + 1) := by omega
      _ ≤ s ^ 8 * s ^ (a + 1) :=
        Nat.mul_le_mul_right _ ((by decide : 5632 ≤ 3 ^ 8).trans (Nat.pow_le_pow_left hs 8))
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)

private theorem renegarAugmentedPower_pos (stage : ℕ) : 1 ≤ renegarAugmentedPower stage := by
  have h : 1 ≤ 2 ^ stage := Nat.two_pow_pos _
  unfold renegarAugmentedPower
  omega

private theorem renegarAugmentedPower_mono : Monotone renegarAugmentedPower := by
  intro j k h
  unfold renegarAugmentedPower
  exact Nat.sub_le_sub_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)) _

private theorem renegarAugmentedAdvance_caps (shape : RealQEShape) (stage : ℕ)
    (p : RenegarBlockParameters)
    (hTests : WithinExponent (renegarBlockScale shape ^ renegarAugmentedPower stage) p.tests)
    (hDegree : WithinExponent (renegarBlockScale shape ^ renegarAugmentedPower stage) p.degree) :
    let n := renegarBlockWidthFromRight shape stage
    let q := p.advanceAugmented n 0
    WithinExponent (renegarBlockScale shape ^ renegarAugmentedPower (stage + 1)) q.tests ∧
      WithinExponent (renegarBlockScale shape ^ renegarAugmentedPower (stage + 1)) q.degree := by
  intro n q
  let s := renegarBlockScale shape
  let a := renegarAugmentedPower stage
  let L := s ^ a
  have hs : 3 ≤ s := renegarBlockScale_three_le shape
  have hn : n + 2 ≤ s := by
    have hi := renegarBlockWidthFromRight_le shape stage
    unfold s n renegarBlockScale RealQEShape.geometrySize at *
    omega
  change WithinExponent L p.degree at hDegree
  have hEven : WithinExponent (L + 2) p.evenDegree :=
    ((show WithinExponent 1 2 by decide).mul hDegree.succ).mono (by omega)
  obtain ⟨hCount, hNext⟩ := augmentedProjection_resourceBounds hn
    (hTests.mono (Nat.le_add_right L 2)) hEven (hDegree.mono (Nat.le_add_right L 2))
  have hAll := (samplingAugmentedBudget_le hs (renegarAugmentedPower_pos stage)).1
  rw [renegarAugmentedPower_succ]
  exact ⟨hCount.mono hAll, hNext.mono hAll⟩

/-- The static augmented recurrence bounds both the number and the degree of tests at every
stage. -/
theorem renegarAugmentedParameters_shapeCaps (limit stage : ℕ) (shape : RealQEShape) :
    let L := renegarBlockScale shape ^ renegarAugmentedPower stage
    let p := renegarAugmentedParameters limit shape stage
    WithinExponent L p.tests ∧ WithinExponent L p.degree := by
  intro L p
  induction stage with
  | zero =>
    have h : shape.atomCount ≤ renegarBlockScale shape ∧ shape.degreeBound ≤ renegarBlockScale
      shape := by
      unfold renegarBlockScale RealQEShape.geometrySize
      omega
    change WithinExponent (renegarBlockScale shape ^ 1) shape.atomCount ∧
      WithinExponent (renegarBlockScale shape ^ 1) shape.degreeBound
    simpa only [pow_one] using
      And.intro ((self _).narrow h.1) ((self _).narrow h.2)
  | succ stage ih =>
    change WithinExponent _ (renegarAugmentedParameters limit shape (stage + 1)).tests ∧
      WithinExponent _ (renegarAugmentedParameters limit shape (stage + 1)).degree
    rw [renegarAugmentedParameters]
    by_cases active : stage < shape.blocks.length
    · rw [ite_eq_left active]
      exact renegarAugmentedAdvance_caps shape stage _ ih.1 ih.2
    · rw [ite_eq_right active]
      have hi := Nat.pow_le_pow_right (Nat.zero_lt_of_lt (by
        have := renegarBlockScale_three_le shape; omega : 1 < renegarBlockScale shape))
        (renegarAugmentedPower_mono (Nat.le_succ stage))
      exact ⟨ih.1.mono hi, ih.2.mono hi⟩

/-- The single fixed allowance bounds the projected weight increment at any active stage. -/
theorem renegarAugmentedProjectionExponent_stage (limit stage : ℕ) (shape : RealQEShape)
    (hstage : stage ≤ limit) :
    samplingAugmentedWeightExponent (renegarBlockScale shape)
      (renegarBlockScale shape ^ renegarAugmentedPower stage + 2)
        ≤ renegarAugmentedProjectionExponent limit shape := by
  have hs := renegarBlockScale_three_le shape
  apply ((samplingAugmentedBudget_le hs (renegarAugmentedPower_pos stage)).2).trans
  rw [← renegarAugmentedPower_succ]
  exact Nat.pow_le_pow_right (by omega) (renegarAugmentedPower_mono (Nat.succ_le_succ hstage))

end PolynomialSystems
