import SchubertSandwich.AlgebraicAlgorithms.Sturm.Arithmetic.Symbolic.Route
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Polynomials.TruncatedPolynomialPower

/-! # Reading padded coefficient banks for a tagged Sturm determinant -/

namespace RelativizedClasses

open PolynomialSystems PolynomialSystems.SturmMatrixTag
open scoped Polynomial

private abbrev Coeff (vars : ℕ) := MvPolynomial (Fin vars) ℤ

/-- The input contains the left coefficients followed by the right coefficients.
Each is stored as a contiguous radix coefficient prefix. -/
noncomputable def sturmCoefficientBits {q vars : ℕ} (base count : ℕ) (p r : (Coeff vars)[X])
    (wire : ℕ) : Bool :=
  let W := 2 ^ q * 2 ^ q
  let block := wire / W
  let c := if block < count then p.coeff block else r.coeff (block - count)
  polynomialPrefixBits (radixWordPolynomial base c)
    ⟨wire % W, Nat.mod_lt _ (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))⟩

/-- The packed coefficient bit reads from the first polynomial below the block count and the second
polynomial thereafter. -/
theorem sturmCoefficientBits_block {q vars : ℕ} (base count : ℕ) (p r : (Coeff vars)[X])
    (block : ℕ) (bit : Fin (2 ^ q * 2 ^ q)) :
    sturmCoefficientBits (q := q) base count p r (block * (2 ^ q * 2 ^ q) + bit.val) =
      polynomialPrefixBits (radixWordPolynomial base
        (if block < count then p.coeff block else r.coeff (block - count))) bit := by
  let W := 2 ^ q * 2 ^ q
  have hW : 0 < W := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have hd : (block * W + bit.val) / W = block := by
    rw [Nat.mul_comm block W, Nat.mul_add_div hW, Nat.div_eq_of_lt bit.isLt, Nat.add_zero]
  have hm : (block * W + bit.val) % W = bit.val := by
    rw [Nat.mul_comm block W, Nat.mul_add_mod, Nat.mod_eq_of_lt bit.isLt]
  change polynomialPrefixBits (radixWordPolynomial base
    (if (block * W + bit.val) / W < count then p.coeff ((block * W + bit.val) / W)
      else r.coeff ((block * W + bit.val) / W - count))) _ = _
  rw [hd]
  exact congrArg _ (Fin.ext hm)

/-- Every bit of the radix-encoded zero polynomial prefix is false. -/
theorem sturmPrefix_zero {q vars : ℕ} (base : ℕ) (bit : Fin (2 ^ q * 2 ^ q)) :
    polynomialPrefixBits (radixWordPolynomial base (0 : Coeff vars)) bit = false := by
  simpa only [radixWordPolynomial, map_zero, Polynomial.map_zero] using polynomialPrefixBits_zero
    bit

/-- Only bit zero of the radix-encoded unit polynomial prefix is true. -/
theorem sturmPrefix_one {q vars : ℕ} (base : ℕ) (bit : Fin (2 ^ q * 2 ^ q)) :
    polynomialPrefixBits (radixWordPolynomial base (1 : Coeff vars)) bit = decide (bit.val
      = 0) := by
  simpa only [radixWordPolynomial, map_one, Polynomial.map_one] using polynomialPrefixBits_one bit

/-- Entry wiring gives the exact polynomial at that matrix slot. -/
theorem sturmEntryGate_eval {q vars : ℕ} (base count : ℕ) (t : SturmMatrixTag) (slot row col : ℕ)
    (p r : (Coeff vars)[X]) (hp : p.natDegree < count) (hr : r.natDegree < count)
    (bit : Fin (2 ^ q * 2 ^ q)) :
    (sturmEntryGate t slot count (2 ^ q * 2 ^ q) row col bit.val).eval
        (sturmCoefficientBits (q := q) base count p r) =
      polynomialPrefixBits (radixWordPolynomial base ((t.entry slot row col).read p r)) bit := by
  unfold sturmEntryGate
  cases tag : t.entry slot row col with
  | zero => exact (sturmPrefix_zero (vars := vars) base bit).symm
  | one => exact (sturmPrefix_one (vars := vars) base bit).symm
  | left k =>
    change (if k < count then AddressedGate.copy (k * (2 ^ q * 2 ^ q) + bit.val)
      else AddressedGate.constant false).eval _ =
      polynomialPrefixBits (radixWordPolynomial base (p.coeff k)) bit
    by_cases hk : k < count
    · rw [ite_eq_left hk, AddressedGate.eval, sturmCoefficientBits_block, ite_eq_left hk]
    · rw [ite_eq_right hk, AddressedGate.eval]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_le (Nat.le_of_not_gt hk)),
        sturmPrefix_zero]
  | right k =>
    change (if k < count then AddressedGate.copy ((count + k) * (2 ^ q * 2 ^ q) + bit.val)
      else AddressedGate.constant false).eval _ =
      polynomialPrefixBits (radixWordPolynomial base (r.coeff k)) bit
    by_cases hk : k < count
    · rw [ite_eq_left hk, AddressedGate.eval, sturmCoefficientBits_block,
        ite_eq_right (not_lt_of_ge (Nat.le_add_right count k)), Nat.add_sub_cancel_left]
    · rw [ite_eq_right hk, AddressedGate.eval]
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hr.trans_le (Nat.le_of_not_gt hk)),
        sturmPrefix_zero]

/-- Copy gates for active entries stay within the coefficient storage. -/
theorem sturmEntryGate_copy_lt {width count : ℕ} (t : SturmMatrixTag) (slot row col : ℕ)
    (bit : Fin width) {address : ℕ}
    (h : sturmEntryGate t slot count width row col bit.val = .copy address) :
    address < (2 * count) * width := by
  unfold sturmEntryGate at h
  cases tag : t.entry slot row col with
  | zero => simp only [tag, reduceCtorEq] at h
  | one => simp only [tag, reduceCtorEq] at h
  | left k =>
    simp only [tag] at h
    split at h
    · case isTrue hk =>
      simp only [AddressedGate.copy.injEq] at h
      rw [← h]
      have hidx : k < 2 * count := hk.trans_le (by omega)
      exact block_address_lt (⟨k, hidx⟩ : Fin (2 * count)) bit
    · contradiction
  | right k =>
    simp only [tag] at h
    split at h
    · case isTrue hk =>
      simp only [AddressedGate.copy.injEq] at h
      rw [← h]
      have hidx : count + k < 2 * count := by omega
      exact block_address_lt (⟨count + k, hidx⟩ : Fin (2 * count)) bit
    · contradiction

/-- A tagged entry gate depends only on the two packed coefficient prefixes. -/
theorem sturmEntryGate_congr {width count : ℕ} (t : SturmMatrixTag) (slot row col : ℕ)
    (bit : Fin width) (x y : ℕ → Bool) (h : ∀ k < (2 * count) * width, x k = y k) :
    (sturmEntryGate t slot count width row col bit.val).eval x =
      (sturmEntryGate t slot count width row col bit.val).eval y := by
  cases tag : t.entry slot row col with
  | zero => simp only [sturmEntryGate, tag, AddressedGate.eval]
  | one => simp only [sturmEntryGate, tag, AddressedGate.eval]
  | left k =>
    by_cases hk : k < count
    · have e : sturmEntryGate t slot count width row col bit.val = .copy (k * width + bit.val) := by
        simp only [sturmEntryGate, tag, ite_eq_left hk]
      rw [e, AddressedGate.eval, AddressedGate.eval]
      exact h _ (sturmEntryGate_copy_lt t slot row col bit e)
    · simp only [sturmEntryGate, tag, ite_eq_right hk, AddressedGate.eval]
  | right k =>
    by_cases hk : k < count
    · have e : sturmEntryGate t slot count width row col bit.val =
          .copy ((count + k) * width + bit.val) := by
        simp only [sturmEntryGate, tag, ite_eq_left hk]
      rw [e, AddressedGate.eval, AddressedGate.eval]
      exact h _ (sturmEntryGate_copy_lt t slot row col bit e)
    · simp only [sturmEntryGate, tag, ite_eq_right hk, AddressedGate.eval]

end RelativizedClasses
