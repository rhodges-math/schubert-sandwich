import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Product.Reduction

/-! # Block sums and the value of the final word product -/

namespace RelativizedClasses

open Complexity LinearProgramming

/-- A block wholly inside the input range sums its contiguous interval of partial products. -/
theorem wordProductLevel_eq_sum {n : ℕ} (x y : ZMod (2 ^ n)) (r : ℕ) (b : Fin n)
    (hb : (b.val + 1) * 2 ^ r ≤ n) :
    wordProductLevel x y r b =
      ∑ j ∈ Finset.range (2 ^ r),
        if y.val.testBit (b.val * 2 ^ r + j) then x * 2 ^ (b.val * 2 ^ r + j) else 0 := by
  induction r generalizing b with
  | zero =>
    simp [wordProductLevel, shiftedMultiplicand, modularBit]
    rfl
  | succ r ih =>
    let w := 2 ^ r
    have hw : 0 < w := Nat.pow_pos (by decide)
    have hs : (2 * b.val + 2) * w ≤ n := by
      convert hb using 1
      rw [pow_succ]
      dsimp only [w]
      ring
    have hpair : 2 * b.val + 2 ≤ n :=
      (Nat.le_mul_of_pos_right _ hw).trans hs
    have hleft : (productLeftBlock b).val = 2 * b.val :=
      Nat.mod_eq_of_lt (by omega)
    have hright : (productRightBlock b).val = 2 * b.val + 1 :=
      Nat.mod_eq_of_lt (by omega)
    have hl : ((productLeftBlock b).val + 1) * w ≤ n := by
      rw [hleft]
      exact (Nat.mul_le_mul_right _ (by omega : 2 * b.val + 1 ≤ 2 * b.val + 2)).trans hs
    have hr : ((productRightBlock b).val + 1) * w ≤ n := by
      rw [hright]
      exact hs
    rw [wordProductLevel, ih _ hl, ih _ hr, hleft, hright, pow_succ, Nat.mul_two,
      Finset.sum_range_add]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      have he : 2 * b.val * w + j = b.val * (w + w) + j := by ring
      rw [he]
    · apply Finset.sum_congr rfl
      intro j _
      have he : (2 * b.val + 1) * w + j = b.val * (w + w) + (w + j) := by ring
      rw [he]

private theorem shiftedProductTerms_indexed_sum {n : ℕ} (x : ZMod (2 ^ n))
    (start : ℕ) (bits : List Bool) :
    (shiftedProductTerms x start bits).prod.toAdd =
      ∑ i : Fin bits.length, if bits[i.val] then x * 2 ^ (start + i.val) else 0 := by
  induction bits generalizing start with
  | nil => simp [shiftedProductTerms]
  | cons bit bits ih =>
    simp only [shiftedProductTerms, List.prod_cons, toAdd_mul, toAdd_ofAdd, ih, List.length_cons,
      Fin.sum_univ_succ, Fin.val_zero, Nat.add_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ, Nat.add_right_comm start 1, Nat.add_assoc]
    rfl

/-- The unique top block is the product in the fixed-width modular ring. -/
theorem wordProductLevel_final {q : ℕ} (x y : ZMod (2 ^ (2 ^ q))) :
    wordProductLevel x y q (0 : Fin (2 ^ q)) = x * y := by
  let n := 2 ^ q
  let : NeZero (2 ^ n : ℕ) := ⟨pow_ne_zero _ (by decide)⟩
  let Y := modularWord n y
  have hy : (binValLE Y : ZMod (2 ^ n)) = y := by
    change (binValLE (Nat.toBitsLE n y.val) : ZMod (2 ^ n)) = y
    rw [binValLE_toBitsLE, Nat.mod_eq_of_lt y.val_lt, ZMod.natCast_zmod_val]
  have hprod := shiftedProductTerms_prod x 0 Y
  rw [pow_zero, mul_one, hy] at hprod
  have hsum : (shiftedProductTerms x 0 Y).prod.toAdd =
      ∑ j ∈ Finset.range n, if y.val.testBit j then x * 2 ^ j else 0 := by
    change (shiftedProductTerms x 0 (modularWord n y)).prod.toAdd = _
    rw [modularWord_eq_ofFn, shiftedProductTerms_indexed_sum]
    simp only [Nat.zero_add, List.getElem_ofFn, modularBit]
    let term := fun j : ℕ => if y.val.testBit j then x * 2 ^ j else 0
    simpa only [List.length_ofFn] using
      (Fin.sum_univ_eq_sum_range term (List.ofFn (modularBit y)).length)
  have hb : ((0 : Fin (2 ^ q)).val + 1) * 2 ^ q ≤ 2 ^ q := by simp
  rw [wordProductLevel_eq_sum x y q _ hb]
  change (∑ j ∈ Finset.range n,
    if y.val.testBit (0 * n + j) then x * 2 ^ (0 * n + j) else 0) = x * y
  simpa only [zero_mul, zero_add, ← hsum] using hprod

end RelativizedClasses
