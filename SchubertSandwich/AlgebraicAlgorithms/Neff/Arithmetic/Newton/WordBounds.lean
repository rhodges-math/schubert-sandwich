import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Newton.Cramer
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Padded.DeterminantCircuit

/-! # Word sizes for the cleared Newton system and its Cramer determinants -/

namespace PolynomialSystems

open Matrix Finset RelativizedClasses
open scoped Matrix BigOperators

/-- Each cleared entry has room for every denominator and one row index. -/
def newtonIntegerEntryBits (degree momentBits : ℕ) : ℕ :=
  (degree + 1) + momentBits * (degree + 1)

private theorem newtonCommonDenominator_le {degree cap : ℕ}
    {a : Fin (degree + 1) → GaussianFraction} (h : ∀ j, (a j).Fits cap) :
    newtonCommonDenominator a ≤ 2 ^ (cap * (degree + 1)) := by
  unfold newtonCommonDenominator
  rw [pow_mul]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    (Finset.prod_le_pow_card Finset.univ (fun j => (a j).denominator) (2 ^ cap) (fun j _ =>
      (h j).2))

private theorem newtonMomentNumerator_le {degree cap : ℕ}
    {a : Fin (degree + 1) → GaussianFraction} (h : ∀ j, (a j).Fits cap)
    (i : Fin (degree + 1)) (imag : Bool) :
    (newtonMomentNumerator a i imag).natAbs ≤ 2 ^ (cap * (degree + 1)) := by
  have hi : (if imag then (a i).imag else (a i).real).natAbs ≤ 2 ^ cap := by
    cases imag
    · exact (Nat.le_add_right _ _).trans (h i).1
    · exact (Nat.le_add_left _ _).trans (h i).1
  have htail := Finset.prod_le_pow_card (Finset.univ.erase i) (fun j => (a j).denominator)
    (2 ^ cap) (fun j _ => (h j).2)
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
    Nat.add_sub_cancel] at htail
  rw [newtonMomentNumerator, Int.natAbs_mul, Int.natAbs_natCast, pow_mul, pow_succ']
  exact Nat.mul_le_mul hi htail

private theorem newtonIntegerEntry_abs {degree cap : ℕ}
    {a : Fin (degree + 1) → GaussianFraction} (h : ∀ j, (a j).Fits cap)
    (row col : Fin (degree + 1)) (r c : Fin 2) :
    |newtonIntegerEntry a row col r c| ≤ (2 : ℤ) ^ newtonIntegerEntryBits degree cap := by
  rw [← Int.natCast_natAbs]
  suffices hh : (newtonIntegerEntry a row col r c).natAbs ≤ 2 ^ newtonIntegerEntryBits degree cap by
    exact_mod_cast hh
  have hpos : 0 < (2 : ℕ) := by decide
  have hB : 2 ^ (cap * (degree + 1)) ≤ 2 ^ newtonIntegerEntryBits degree cap :=
    Nat.pow_le_pow_right hpos (Nat.le_add_left _ _)
  unfold newtonIntegerEntry
  split
  · split
    · rw [Int.natAbs_natCast, newtonIntegerEntryBits, pow_add]
      have hr : max 1 row.val ≤ degree + 1 := max_le (Nat.succ_pos _) row.isLt.le
      exact Nat.mul_le_mul (hr.trans Nat.lt_two_pow_self.le) (newtonCommonDenominator_le h)
    · exact Nat.zero_le _
  · split
    · rename_i _ hlt
      let k : Fin (degree + 1) := ⟨row.val - col.val, (Nat.sub_le _ _).trans_lt row.isLt⟩
      have hbound := (newtonMomentNumerator_le h k (decide (r ≠ c))).trans hB
      split
      · simpa only [Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow, show (-1 : ℤ).natAbs
          = 1 from rfl,
          one_pow, one_mul] using hbound
      · simpa only [Int.natAbs_mul, Int.natAbs_pow, show (-1 : ℤ).natAbs = 1 from rfl,
          one_pow, one_mul]
          using hbound
    · exact Nat.zero_le _

/-- Bound all matrix words in the interleaved rational recovery. -/
theorem newtonIntegerMatrix_abs {degree cap : ℕ}
    {a : Fin (degree + 1) → GaussianFraction} (h : ∀ j, (a j).Fits cap)
    (i j : Fin ((degree + 1) * 2)) :
    |newtonIntegerMatrix a i j| ≤ (2 : ℤ) ^ newtonIntegerEntryBits degree cap :=
  newtonIntegerEntry_abs h (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm j).1
    (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm j).2

/-- Replacement columns are no larger than the same entry envelope. -/
theorem newtonIntegerCramerMatrix_abs {degree cap : ℕ}
    {a : Fin (degree + 1) → GaussianFraction} (h : ∀ j, (a j).Fits cap)
    (column i j : Fin ((degree + 1) * 2)) :
    |((newtonIntegerMatrix a).updateCol column (newtonIntegerRightSide a)) i j| ≤
      (2 : ℤ) ^ newtonIntegerEntryBits degree cap := by
  rw [Matrix.updateCol_apply]
  by_cases he : j = column
  · rw [ite_eq_left he, newtonIntegerRightSide]
    split
    · have hd := (newtonCommonDenominator_le h).trans
        (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_left _ _ :
          cap * (degree + 1) ≤ newtonIntegerEntryBits degree cap))
      rw [abs_of_nonneg (Int.natCast_nonneg _)]
      exact_mod_cast hd
    · simp
  · rw [ite_eq_right he]
    exact newtonIntegerMatrix_abs h i j

/-- One determinant width suffices for every scaled numerator and its positive denominator. -/
def newtonIntegerDeterminantBits (degree momentBits : ℕ) : ℕ :=
  let n := (degree + 1) * 2
  (n + newtonIntegerEntryBits degree momentBits) * n

end PolynomialSystems
