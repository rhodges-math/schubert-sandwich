import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.ConvolutionSeparated
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.PackedTwoRecords

/-! # Row-major storage for matrices of modular polynomial prefixes -/

namespace RelativizedClasses

open scoped Polynomial Matrix

/-- An entry occupies an entire coefficient prefix. Padding outside the shape is zero. -/
def paddedPolynomialMatrixBits {q rows columns : ℕ}
    (A : Matrix (Fin rows) (Fin columns) ((ZMod (2 ^ (2 ^ q)))[X]))
    (wire : Fin ((2 ^ q * 2 ^ q) * (2 ^ q * 2 ^ q))) : Bool :=
  let N := 2 ^ q
  let W := N * N
  let entry := wire.val / W
  if hi : entry / N < rows then
    if hj : entry % N < columns then
      polynomialPrefixBits (A ⟨entry / N, hi⟩ ⟨entry % N, hj⟩)
        ⟨wire.val % W, Nat.mod_lt _ (Nat.mul_pos (Nat.two_pow_pos q) (Nat.two_pow_pos q))⟩
    else false
  else false

/-- The padded square stores the full prefix of every entry inside both bounds. -/
theorem paddedPolynomialMatrixBits_at {q rows columns : ℕ}
    (A : Matrix (Fin rows) (Fin columns) ((ZMod (2 ^ (2 ^ q)))[X]))
    (i : Fin rows) (j : Fin columns) (hi : i.val < 2 ^ q) (hj : j.val < 2 ^ q)
    (bit : Fin (2 ^ q * 2 ^ q)) :
    paddedPolynomialMatrixBits A
      ⟨(i.val * 2 ^ q + j.val) * (2 ^ q * 2 ^ q) + bit.val,
        block_address_lt (polynomialPrefixAddress ⟨i.val, hi⟩ ⟨j.val, hj⟩) bit⟩ =
      polynomialPrefixBits (A i j) bit := by
  let row : Fin (2 ^ q) := ⟨i.val, hi⟩
  let col : Fin (2 ^ q) := ⟨j.val, hj⟩
  let entry := polynomialPrefixAddress row col
  have hd := block_address_div entry bit
  have hm := block_address_mod entry bit
  have hi' := block_address_div row col
  have hj' := block_address_mod row col
  change
    (if h : ((entry.val * (2 ^ q * 2 ^ q) + bit.val) / (2 ^ q * 2 ^ q)) / 2 ^ q < rows then
      if k : ((entry.val * (2 ^ q * 2 ^ q) + bit.val) / (2 ^ q * 2 ^ q)) % 2 ^ q < columns then
        polynomialPrefixBits (A ⟨_, h⟩ ⟨_, k⟩)
          ⟨(entry.val * (2 ^ q * 2 ^ q) + bit.val) % (2 ^ q * 2 ^ q), _⟩
      else false else false) = _
  simp only [hd, hm]
  change
    (if h : (row.val * 2 ^ q + col.val) / 2 ^ q < rows then
      if k : (row.val * 2 ^ q + col.val) % 2 ^ q < columns then
        polynomialPrefixBits (A ⟨_, h⟩ ⟨_, k⟩) ⟨bit.val, _⟩
      else false else false) = _
  rw [hi', hj', dite_eq_left i.isLt, dite_eq_left j.isLt]


/-- Pack the left and the right matrix into two consecutive padded squares. -/
abbrev polynomialMatrixProductBits {q rows middle columns : ℕ}
    (A : Matrix (Fin rows) (Fin middle) ((ZMod (2 ^ (2 ^ q)))[X]))
    (B : Matrix (Fin middle) (Fin columns) ((ZMod (2 ^ (2 ^ q)))[X])) :
    Fin (2 * ((2 ^ q * 2 ^ q) * (2 ^ q * 2 ^ q))) → Bool :=
  carryInputs (paddedPolynomialMatrixBits A) (paddedPolynomialMatrixBits B)

/-- A left operand is read from the first padded square. -/
theorem polynomialMatrixProductBits_left {q rows middle columns : ℕ}
    (A : Matrix (Fin rows) (Fin middle) ((ZMod (2 ^ (2 ^ q)))[X]))
    (B : Matrix (Fin middle) (Fin columns) ((ZMod (2 ^ (2 ^ q)))[X]))
    (i : Fin rows) (k : Fin middle) (hi : i.val < 2 ^ q) (hk : k.val < 2 ^ q)
    (bit : Fin (2 ^ q * 2 ^ q)) :
    (bitSource _).contents (polynomialMatrixProductBits A B) 0
      ((i.val * 2 ^ q + k.val) * (2 ^ q * 2 ^ q) + bit.val) = polynomialPrefixBits (A i k) bit := by
  let entry := polynomialPrefixAddress ⟨i.val, hi⟩ ⟨k.val, hk⟩
  let wire : Fin ((2 ^ q * 2 ^ q) * (2 ^ q * 2 ^ q)) :=
    ⟨entry.val * (2 ^ q * 2 ^ q) + bit.val, block_address_lt entry bit⟩
  exact (bitSource_carryInputs_first _ _ wire).trans
    (paddedPolynomialMatrixBits_at A i k hi hk bit)

/-- A right operand is read after all bits of the first square. -/
theorem polynomialMatrixProductBits_right {q rows middle columns : ℕ}
    (A : Matrix (Fin rows) (Fin middle) ((ZMod (2 ^ (2 ^ q)))[X]))
    (B : Matrix (Fin middle) (Fin columns) ((ZMod (2 ^ (2 ^ q)))[X]))
    (k : Fin middle) (j : Fin columns) (hk : k.val < 2 ^ q) (hj : j.val < 2 ^ q)
    (bit : Fin (2 ^ q * 2 ^ q)) :
    (bitSource _).contents (polynomialMatrixProductBits A B) 0
      (((2 ^ q * 2 ^ q) + (k.val * 2 ^ q + j.val)) * (2 ^ q * 2 ^ q) + bit.val) =
        polynomialPrefixBits (B k j) bit := by
  let entry := polynomialPrefixAddress ⟨k.val, hk⟩ ⟨j.val, hj⟩
  let wire : Fin ((2 ^ q * 2 ^ q) * (2 ^ q * 2 ^ q)) :=
    ⟨entry.val * (2 ^ q * 2 ^ q) + bit.val, block_address_lt entry bit⟩
  rw [Nat.add_mul, Nat.add_assoc]
  exact (bitSource_carryInputs_second _ _ wire).trans
    (paddedPolynomialMatrixBits_at B k j hk hj bit)

end RelativizedClasses
