import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Polynomial.Product
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Matrices.Polynomial.ProductInput
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Polynomials.TruncatedPolynomialPower
import Mathlib.Data.Matrix.Mul

/-! # Correctness of rectangular matrix multiplication on modular coefficient prefixes -/

namespace RelativizedClasses

open scoped Polynomial BigOperators Matrix

private theorem columns_pos {o rows columns : ℕ} (h : o < rows * columns) : 0 < columns := by
  by_contra! le
  have zero : columns = 0 := by omega
  simp [zero] at h

private theorem row_at_lt {o rows columns : ℕ} (h : o < rows * columns) : o / columns < rows :=
  (Nat.div_lt_iff_lt_mul (columns_pos h)).2 h

private noncomputable abbrev matrixOperands {q rows middle columns : ℕ}
    (A : Matrix (Fin rows) (Fin middle) ((ZMod (2 ^ (2 ^ q)))[X]))
    (B : Matrix (Fin middle) (Fin columns) ((ZMod (2 ^ (2 ^ q)))[X]))
    (o term : ℕ) : ((ZMod (2 ^ (2 ^ q)))[X]) × ((ZMod (2 ^ (2 ^ q)))[X]) :=
  if h : o < rows * columns ∧ term < middle then
    (A ⟨o / columns, row_at_lt h.1⟩ ⟨term, h.2⟩,
      B ⟨term, h.2⟩ ⟨o % columns, Nat.mod_lt _ (columns_pos h.1)⟩)
  else (0, 0)

private def twoFactors {R : Type*} [One R] (values : R × R) (factor : ℕ) : R :=
  if factor = 0 then values.1 else if factor = 1 then values.2 else 1

private theorem twoFactors_prod {R : Type*} [CommMonoid R] (values : R × R)
    {N : ℕ} (hN : 1 < N) : ∏ j ∈ Finset.range N, twoFactors values j = values.1 * values.2 := by
  have hzero : 0 ∈ Finset.range N := Finset.mem_range.2 (by omega)
  have hone : 1 ∈ (Finset.range N).erase 0 := Finset.mem_erase.2 ⟨by decide, Finset.mem_range.2 hN⟩
  rw [← Finset.prod_erase_mul _ _ hzero, ← Finset.prod_erase_mul _ _ hone]
  have hrest : ∏ j ∈ ((Finset.range N).erase 0).erase 1, twoFactors values j = 1 := by
    apply Finset.prod_eq_one
    intro j hj
    have h1 := Finset.ne_of_mem_erase hj
    have h0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
    simp [twoFactors, h0, h1]
  rw [hrest]
  simp [twoFactors, mul_comm]

private theorem factor_eval {q rows middle columns : ℕ}
    (A : Matrix (Fin rows) (Fin middle) ((ZMod (2 ^ (2 ^ q)))[X]))
    (B : Matrix (Fin middle) (Fin columns) ((ZMod (2 ^ (2 ^ q)))[X]))
    (hshape : rows * columns ≤ 2 ^ q) (hmiddle : middle ≤ 2 ^ q)
    (o term factor : Fin (2 ^ q)) (bit : Fin (2 ^ q * 2 ^ q)) :
    (polynomialMatrixProductFactor q rows middle columns o.val term.val factor.val bit.val).eval
      ((polynomialMatrixProductSource q).contents (polynomialMatrixProductBits A B) 0) =
    polynomialPrefixBits (twoFactors (matrixOperands A B o.val term.val) factor.val) bit := by
  have left (valid : o.val < rows * columns ∧ term.val < middle) :
      o.val / columns < 2 ^ q := by
    have hcols := columns_pos valid.1
    have hrow := row_at_lt valid.1
    have hrows : rows ≤ rows * columns := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left rows (show 1 ≤ columns by omega)
    exact hrow.trans_le (hrows.trans hshape)
  have right (valid : o.val < rows * columns ∧ term.val < middle) :
      o.val % columns < 2 ^ q := by
    have hc := columns_pos valid.1
    have hr : 1 ≤ rows := (Nat.zero_le _).trans_lt (row_at_lt valid.1)
    have hcols : columns ≤ rows * columns := by
      simpa only [Nat.one_mul] using Nat.mul_le_mul_right columns hr
    exact (Nat.mod_lt _ hc).trans_le (hcols.trans hshape)
  by_cases hf : factor.val = 0
  · by_cases h : o.val < rows * columns ∧ term.val < middle
    · simp only [polynomialMatrixProductFactor, hf, ite_true, h, AddressedGate.eval,
        twoFactors, matrixOperands]
      exact polynomialMatrixProductBits_left A B ⟨_, row_at_lt h.1⟩ ⟨_, h.2⟩
        (left h) (h.2.trans_le hmiddle) bit
    · simp [polynomialMatrixProductFactor, hf, h, AddressedGate.eval, twoFactors,
        matrixOperands, polynomialPrefixBits_zero]
  by_cases h1 : factor.val = 1
  · by_cases h : o.val < rows * columns ∧ term.val < middle
    · simp [polynomialMatrixProductFactor, h1, h, AddressedGate.eval, twoFactors, matrixOperands]
      exact polynomialMatrixProductBits_right A B ⟨_, h.2⟩ ⟨_, Nat.mod_lt _ (columns_pos h.1)⟩
        (h.2.trans_le hmiddle) (right h) bit
    · simp [polynomialMatrixProductFactor, h1, h, AddressedGate.eval, twoFactors,
        matrixOperands, polynomialPrefixBits_zero]
  · simp only [polynomialMatrixProductFactor, hf, h1, ite_false, AddressedGate.eval,
      twoFactors, polynomialPrefixBits_one]

private theorem matrixOperands_sum {q rows middle columns : ℕ}
    (A : Matrix (Fin rows) (Fin middle) ((ZMod (2 ^ (2 ^ q)))[X]))
    (B : Matrix (Fin middle) (Fin columns) ((ZMod (2 ^ (2 ^ q)))[X]))
    (hmiddle : middle ≤ 2 ^ q) (i : Fin rows) (j : Fin columns) :
    (∑ term : Fin (2 ^ q),
      (matrixOperands A B (i.val * columns + j.val) term.val).1 *
        (matrixOperands A B (i.val * columns + j.val) term.val).2) = (A * B) i j := by
  have hout : i.val * columns + j.val < rows * columns := block_address_lt i j
  let f := fun term : ℕ =>
    (matrixOperands A B (i.val * columns + j.val) term).1 *
      (matrixOperands A B (i.val * columns + j.val) term).2
  change (∑ term : Fin (2 ^ q), f term.val) = _
  rw [Fin.sum_univ_eq_sum_range, Matrix.mul_apply]
  have hs : Finset.range middle ⊆ Finset.range (2 ^ q) := Finset.range_mono hmiddle
  rw [← Finset.sum_subset hs, ← Fin.sum_univ_eq_sum_range]
  · apply Finset.sum_congr rfl
    intro term _
    simp only [f, matrixOperands, hout, term.isLt, and_self, dite_true,
      block_address_div i j, block_address_mod i j]
  · intro term _ h
    have ht : ¬ term < middle := (fun ht => h (Finset.mem_range.2 ht))
    simp [f, matrixOperands, ht]

/-- The terminal row-major prefix is the exact modular polynomial product at every entry. -/
theorem polynomialMatrixProduct_contents {q rows middle columns : ℕ}
    (A : Matrix (Fin rows) (Fin middle) ((ZMod (2 ^ (2 ^ q)))[X]))
    (B : Matrix (Fin middle) (Fin columns) ((ZMod (2 ^ (2 ^ q)))[X]))
    (hq : 0 < q) (hshape : rows * columns ≤ 2 ^ q) (hmiddle : middle ≤ 2 ^ q)
    (i : Fin rows) (j : Fin columns) (bit : Fin (2 ^ q * 2 ^ q)) :
    let S := polynomialMatrixProductSchedule q rows middle columns
    S.contents (polynomialMatrixProductBits A B) S.depth
      ((i.val * columns + j.val) * (densePolynomialSumBank q q).width + bit.val) =
        polynomialPrefixBits ((A * B) i j) bit := by
  let o : Fin (2 ^ q) := ⟨_, (block_address_lt i j).trans_le hshape⟩
  let values (out term factor : ℕ) := twoFactors (matrixOperands A B out term) factor
  refine (polynomialProductSums_routedContents
    (source := polynomialMatrixProductSource q)
    (factor := polynomialMatrixProductFactor q rows middle columns)
    (polynomialMatrixProductBits A B) values (factor_eval A B hshape hmiddle) o bit).trans ?_
  have hN : 1 < (2 : ℕ) ^ q := one_lt_pow₀ (by decide) hq.ne'
  simp only [values, twoFactors_prod _ hN]
  exact congrArg (fun p => polynomialPrefixBits p bit) (matrixOperands_sum A B hmiddle i j)

end RelativizedClasses
