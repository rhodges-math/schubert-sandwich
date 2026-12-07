import SchubertSandwich.AlgebraicAlgorithms.Algebra.Polynomials.TruncatedPolynomialPower

/-! # Generic powers of a fixed-width encoded monoid element -/

namespace RelativizedClasses

/-- Each padded factor is loaded from the input or a static identity encoding. -/
def encodedPowerLoad (bits width power : ℕ) (identity : ℕ → Bool) (wire : ℕ) : AddressedGate :=
  let offset := wire % width
  if offset < bits then
    if wire / width < power then .copy offset else .constant (identity offset)
  else .constant false

/-- Repeated identical inputs and identity padding are fed to the ordered product bank. -/
abbrev encodedPowerSchedule (bits count power : ℕ) (s : LayerSchedule)
    (hresult : s.resultCount = bits) (identity : ℕ → Bool) : LayerSchedule :=
  (bitSource bits).routeInto (encodedProductBank bits count s hresult)
    (encodedPowerLoad bits s.width power identity)

private theorem encodedPowerLoad_packed {A : Type*} [Monoid A] {bits count power : ℕ}
    (s : LayerSchedule) (hlit : s.literalCount = 2 * bits) (hresult : s.resultCount = bits)
    (encode : A → Fin bits → Bool) (p pad : A) (identity : ℕ → Bool)
    (hone : ∀ i : Fin bits, encode 1 i = identity i.val)
    (hpad : ∀ i, encode pad i = false) :
    (fun w : Fin (encodedProductBank bits count s hresult).literalCount =>
      (encodedPowerLoad bits s.width power identity w.val).eval
        ((bitSource bits).contents (encode p) 0)) =
      encodedProductInputs (t := count) s hlit encode (fun j => if j < power then p else 1)
        pad := by
  funext wire
  obtain ⟨j, k, he⟩ := exists_block_address wire
  simp only [encodedPowerLoad, encodedProductInputs, LayerSchedule.packBlocks, he,
    block_address_div j k, block_address_mod j k]
  by_cases hk : k.val < bits
  · have hl : k.val < s.literalCount := by rw [hlit]; omega
    simp only [ite_eq_left hk, dite_eq_left hl, binaryBitInputs, carryInputs, Fin.val_cast,
      dite_eq_left hk]
    by_cases hj : j.val < power
    · simp only [ite_eq_left hj, AddressedGate.eval]
      exact bitSource_contents (encode p) ⟨k.val, hk⟩
    · simp only [ite_eq_right hj, AddressedGate.eval]
      exact (hone ⟨k.val, hk⟩).symm
  · rw [ite_eq_right hk, AddressedGate.eval]
    by_cases hl : k.val < s.literalCount
    · simp only [dite_eq_left hl, binaryBitInputs, carryInputs, Fin.val_cast, dite_eq_right hk,
      hpad]
    · rw [dite_eq_right hl]

/-- Scaling a checked encoded product to fixed exponentiation needs no additional arithmetic. -/
theorem encodedPowerSchedule_eval {A : Type*} [Monoid A] {bits count power : ℕ}
    (hbits : 0 < bits) (hpower : power ≤ 2 ^ count)
    (s : LayerSchedule) (hlit : s.literalCount = 2 * bits) (hresult : s.resultCount = bits)
    (encode : A → Fin bits → Bool) (p pad : A) (identity : ℕ → Bool)
    (hone : ∀ i : Fin bits, encode 1 i = identity i.val) (hpad : ∀ i, encode pad i = false)
    (hmul : ∀ x y i, s.circuit.eval (binaryBitInputs hlit (encode x) (encode y))
      (Fin.cast hresult.symm i) = encode (x * y) i) (i : Fin bits) :
    (encodedPowerSchedule bits count power s hresult identity).circuit.eval (encode p) i =
      encode (p ^ power) i := by
  rw [LayerSchedule.eval_eq_contents, LayerSchedule.routeInto_contents,
    encodedPowerLoad_packed s hlit hresult encode p pad identity hone hpad]
  rw [← LayerSchedule.eval_eq_contents]
  have h := encodedProductBank_eval (t := count) hbits s hlit hresult encode
    (fun j => if j < power then p else 1) pad hmul i
  rw [paddedPowerProduct, min_eq_left hpower] at h
  exact h

/-- Record the polynomially many blocks and logarithmically many product rounds. -/
theorem encodedPowerSchedule_dimensions {bits count power : ℕ} (s : LayerSchedule)
    (hresult : s.resultCount = bits) (identity : ℕ → Bool) :
    (encodedPowerSchedule bits count power s hresult identity).width = max bits (2 ^ count
      * s.width) ∧
    (encodedPowerSchedule bits count power s hresult identity).depth = 1 + count *
      (s.depth + 1) := by
  constructor
  · rfl
  · change 0 + (1 + (0 + count * (s.depth + 1))) = _
    rw [Nat.zero_add, Nat.zero_add]

end RelativizedClasses
