import SchubertSandwich.AlgebraicAlgorithms.Infrastructure.LinearDescriptorBasics
import SchubertSandwich.RelativizedClasses.ExponentialWorkspaceBound
import SchubertSandwich.RelativizedClasses.IndexedReadout.Words.ReadoutResetBudget

/-! # Polynomial costs on the short stage fields of an arithmetic address -/

namespace RelativizedClasses

open Complexity

/-- Every fixed polynomial in a binary length is bounded by a linear function of its value. -/
theorem binarySize_power_le_linear (degree : ℕ) :
    ∃ factor : ℕ, 0 < factor ∧ ∀ q, (q.size + 1) ^ degree ≤ factor * (q + 1) := by
  obtain ⟨cutoff, below⟩ := polynomial_lt_half_exponential 1 degree
  let factor := (cutoff + 1) ^ degree + 1
  refine ⟨factor, by unfold factor; omega, fun q => ?_⟩
  have more : 1 ≤ factor := by unfold factor; omega
  by_cases low : q.size < cutoff
  · exact (Nat.pow_le_pow_left (by omega : q.size + 1 ≤ cutoff + 1) degree).trans
      ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (by omega)))
  by_cases zero : q.size = 0
  · rw [zero, Nat.zero_add, one_pow]
    exact more.trans (Nat.le_mul_of_pos_right _ (by omega))
  have lower : 2 ^ (q.size - 1) ≤ q := by
    by_contra small
    have contradiction := Nat.size_le.mpr (Nat.lt_of_not_ge small)
    omega
  have half : q.size / 2 ≤ q.size - 1 := by omega
  have short := below q.size (by omega)
  simp only [one_mul] at short
  exact short.le.trans ((Nat.pow_le_pow_right (by decide) half).trans
    (lower.trans ((Nat.le_succ q).trans (Nat.le_mul_of_pos_left _ (by omega)))))

/-- A fixed polynomial on the exponent and layer fields fits in linear wire-address space. -/
theorem registerPolynomial_on_binarySize (work : Polynomial ℕ) (a : ℕ) :
    ∃ factor : ℕ, 0 < factor ∧
      ∀ q length, length ≤ a * (q.size + 1) → work.eval length ≤ factor * (q + 1) := by
  obtain ⟨constant, degree, positive, estimate⟩ := registerPolynomial_bound work a
  obtain ⟨factor, factorPos, scale⟩ := binarySize_power_le_linear degree
  refine ⟨constant * factor, Nat.mul_pos positive factorPos, fun q length fits => ?_⟩
  calc
    work.eval length ≤ constant * (q.size + 1) ^ degree :=
      estimate _ (by omega) _ fits
    _ ≤ constant * (factor * (q + 1)) := Nat.mul_le_mul_left _ (scale q)
    _ = _ := (Nat.mul_assoc ..).symm

end RelativizedClasses
