import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Balanced.EncodedProduct
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Flat.MatrixProduct

/-! # Balanced ordered products and powers of padded matrices -/

namespace RelativizedClasses

/-- A balanced product of fixed-width matrices, keeping their original order. -/
abbrev matrixProductBank (q t : ℕ) : LayerSchedule :=
  encodedProductBank (matrixBitWidth q) t (flatMatrixProduct q) rfl

/-- Encode a list of matrix factors in the initial register bank. -/
def matrixProductBankInputs {q t : ℕ} (factors : ℕ → MatrixWord q) :
    Fin (matrixProductBank q t).literalCount → Bool :=
  encodedProductInputs (flatMatrixProduct q) rfl matrixWordBits factors 1

/-- The packed matrix has at least one bit at every word exponent. -/
theorem matrixBitWidth_pos (q : ℕ) : 0 < matrixBitWidth q :=
  Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) (Nat.two_pow_pos _)

/-- The output bits encode the ordered product of the first `2 ^ t` input matrices. -/
theorem matrixProductBank_eval {q t : ℕ} (factors : ℕ → MatrixWord q) (i : Fin (matrixBitWidth q)) :
    (matrixProductBank q t).circuit.eval (matrixProductBankInputs factors) i =
      matrixWordBits (((List.range (2 ^ t)).map factors).prod) i :=
  encodedProductBank_eval (matrixBitWidth_pos q) (flatMatrixProduct q) rfl rfl matrixWordBits
    factors 1
    flatMatrixProduct_eval i

/-- Each level of the balanced product contributes the same depth for routing and matrix
multiplication. -/
theorem matrixProductBank_depth (q t : ℕ) :
    (matrixProductBank q t).depth = t * (6 + 2 * (q * (2 * q + 9))) := by
  change 0 + t * ((flatMatrixProduct q).depth + 1) = _
  rw [flatMatrixProduct_depth, Nat.zero_add]
  congr 1
  omega

/-- The balanced matrix product has width at most `2 ^ (t + 6 * q + 4)`. -/
theorem matrixProductBank_width_le (q t : ℕ) : (matrixProductBank q t).width ≤ 2 ^ (t + 6 *
    q + 4) := by
  change 2 ^ t * (flatMatrixProduct q).width ≤ _
  simpa only [← Nat.pow_add, Nat.add_assoc] using Nat.mul_le_mul_left (2 ^ t)
    (flatMatrixProduct_width_le q)

/-- A prefix of repeated factors followed by identities equals the corresponding power. -/
theorem prod_range_copies {A : Type*} [Monoid A] (a : A) (n k : ℕ) :
    ((List.range n).map (fun j => if j < k then a else 1)).prod = a ^ min n k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih]
    by_cases h : n < k
    · simp only [List.map_cons, List.map_nil, ite_eq_left h, List.prod_cons, List.prod_nil, mul_one]
      rw [min_eq_left h.le, min_eq_left (Nat.succ_le_of_lt h), pow_succ]
    · have hle := Nat.le_of_not_gt h
      simp only [List.map_cons, List.map_nil, ite_eq_right h, List.prod_cons, List.prod_nil,
        mul_one]
      rw [min_eq_right hle, min_eq_right (hle.trans (Nat.le_succ _))]

end RelativizedClasses
