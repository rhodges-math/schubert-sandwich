import SchubertSandwich.AlgebraicAlgorithms.Sampling.Stationarity.DeformBank.Core
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Berkowitz.UnaryDepth

/-! # Register and depth bounds for the feasibility deformation -/

namespace RelativizedClasses

/-- The carried prefix and the parallel subtraction frame fit a single exponential-width layer. -/
theorem stationarityDeformationBank_resource (source : LayerSchedule) (q rows radix : ℕ)
    (active : ℕ → Bool) (moment : ℕ → ℕ → ℕ → AddressedGate) :
    let bank := stationarityDeformationBank source q rows radix active moment
    bank.depth = source.depth + (2 * q + 12) ∧
      bank.width ≤ max source.width (rows * 2 ^ (3 * q + 5)) := by
  intro bank
  let core := stationarityDeformationCore q rows
  let size := (rows * 2 ^ q) * 2 ^ q
  let width := rows * 2 ^ (3 * q + 4)
  obtain ⟨_, _, hd, hw⟩ := stationarityDeformationBank_size source q rows radix active moment
  have hCore : core.width ≤ width := by
    change (rows * 2 ^ q) * (wordSubtractSchedule q).width ≤ rows * 2 ^ (3 * q + 4)
    refine (Nat.mul_le_mul_left _ (PolynomialSystems.Berkowitz.subtractWidth_le q)).trans ?_
    rw [Nat.mul_assoc, ← pow_add, show q + (2 * q + 4) = 3 * q + 4 by omega]
  have hSize : size ≤ core.width := Nat.mul_le_mul_left _ (wordSubtractSchedule q).resultCount_le
  have hTotal : core.width + size ≤ rows * 2 ^ (3 * q + 5) := by
    calc
      _ ≤ width + width := Nat.add_le_add hCore (hSize.trans hCore)
      _ = _ := by
        have hPower : (2 : ℕ) ^ (3 * q + 5) = 2 ^ (3 * q + 4) * 2 :=
          calc
            _ = 2 ^ ((3 * q + 4) + 1) := congrArg (fun n : ℕ => (2 : ℕ) ^ n) (by omega)
            _ = _ := pow_succ _ _
        unfold width
        rw [hPower, ← Nat.mul_assoc, Nat.mul_two]
  constructor
  · rw [hd, PolynomialSystems.Berkowitz.wordSubtractSchedule_depth]
    omega
  · rw [hw]
    exact max_le (max_le (le_max_left _ _) (hTotal.trans (le_max_right _ _)))
      ((hSize.trans (Nat.le_add_right _ _)).trans (hTotal.trans (le_max_right _ _)))

end RelativizedClasses
