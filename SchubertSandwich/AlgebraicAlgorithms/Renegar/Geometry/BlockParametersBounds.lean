import SchubertSandwich.AlgebraicAlgorithms.Renegar.Geometry.BlockParametersRecurrence
import SchubertSandwich.RealAlgebraicSets.Elimination.BlockDegreeOutput

/-! # Quantitative bounds along the static projection recurrence -/

namespace PolynomialSystems

open WithinExponent

private theorem exponent_advance (limit j : ℕ) (shape : RealQEShape) (source
    : RenegarBlockParameters)
    (tests : WithinExponent (renegarBlockScale shape ^ (1 + 8 * j)) source.tests)
    (degree : WithinExponent (renegarBlockScale shape ^ (1 + 8 * j)) source.degree) :
    let s := renegarBlockScale shape
    let target := source.advance (renegarBlockWidthFromRight shape j)
      (renegarProjectionExponent limit shape)
    WithinExponent (s ^ (1 + 8 * (j + 1))) target.tests ∧
      WithinExponent (s ^ (1 + 8 * (j + 1))) target.degree := by
  intro s target
  let n := renegarBlockWidthFromRight shape j
  let L := s ^ (1 + 8 * j)
  have hs : 3 ≤ s := renegarBlockScale_three_le shape
  have hn : n + 2 ≤ s := by
    have total := renegarBlockWidthFromRight_le shape j
    unfold n s renegarBlockScale RealQEShape.geometrySize at *
    omega
  have hD : WithinExponent (L + 2) source.evenDegree := by
    have bound := (show WithinExponent 1 2 by decide).mul degree.succ
    exact bound.mono (by change 1 + (L + 1) ≤ L + 2; omega)
  obtain ⟨newTests, newDegree⟩ := samplingProjection_resourceBounds
    (n := n) (t := s) hn (tests.mono (Nat.le_add_right L 2)) hD (degree.mono (Nat.le_add_right L 2))
  have exponent :
      24 * ((2 * s + (L + 2) + 4) * (s + 1)) ≤ s ^ (1 + 8 * (j + 1)) := by
    have bound := (Nat.mul_le_mul_right _ (by decide : 24 ≤ 64)).trans
      (projectionExponent_le hs (a := 1 + 8 * j) (by omega))
    simpa only [samplingDimensionExponent, L, show 1 + 8 * j + 8 = 1 + 8 * (j + 1) by omega]
      using bound
  exact ⟨newTests.mono exponent, newDegree.mono exponent⟩

/-- Increasing the previous weight bound by one costs one extra exponent. -/
theorem weight_advance_le_of_le {W A E : ℕ} (hA : 1 ≤ A) (inside : W ≤ A) :
    (W + 1) * 2 ^ E ≤ A * 2 ^ (E + 1) := by
  rw [pow_succ, ← Nat.mul_assoc]
  have sum : W + 1 ≤ A * 2 := by omega
  calc
    _ ≤ (A * 2) * 2 ^ E := Nat.mul_le_mul_right _ sum
    _ = _ := by ac_rfl

end PolynomialSystems
