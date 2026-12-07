import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.Chart.Substitution

/-! # Exact polynomial coefficient and coordinate reads in a chart frame -/

namespace RelativizedClasses

open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private noncomputable def chartInputPolynomial {q : ℕ}
    (coefficients : ℕ → ℕ → (Word q)[X]) (coordinate : ℕ → (Word q)[X]) (slot : ℕ) :
    (Word q)[X] :=
  if slot < 2 ^ q * 2 ^ q then coefficients (slot / 2 ^ q) (slot % 2 ^ q)
  else coordinate (slot - 2 ^ q * 2 ^ q)

/-- A contiguous chart frame holds all coefficient and coordinate prefixes. -/
noncomputable def chartSubstitutionInputs {q n : ℕ}
    (coefficients : ℕ → ℕ → (Word q)[X]) (coordinate : ℕ → (Word q)[X]) :
    Fin (chartSubstitutionSource q n).literalCount → Bool :=
  fun wire =>
    let W := 2 ^ q * 2 ^ q
    polynomialPrefixBits (chartInputPolynomial coefficients coordinate (wire.val / W))
      ⟨wire.val % W, Nat.mod_lt _ (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))⟩

private theorem chartSubstitutionInputs_block {q n : ℕ}
    (coefficients : ℕ → ℕ → (Word q)[X]) (coordinate : ℕ → (Word q)[X])
    (slot : Fin (2 ^ q * 2 ^ q + (n + 1))) (bit : Fin (2 ^ q * 2 ^ q)) :
    (chartSubstitutionSource q n).contents (chartSubstitutionInputs coefficients coordinate) 0
      (slot.val * (2 ^ q * 2 ^ q) + bit.val) =
        polynomialPrefixBits (chartInputPolynomial coefficients coordinate slot.val) bit := by
  let i : Fin ((2 ^ q * 2 ^ q + (n + 1)) * (2 ^ q * 2 ^ q)) :=
    ⟨slot.val * (2 ^ q * 2 ^ q) + bit.val, block_address_lt slot bit⟩
  change (bitSource _).contents _ 0 i.val = _
  rw [bitSource_contents]
  dsimp only [chartSubstitutionInputs]
  rw [show i.val / (2 ^ q * 2 ^ q) = slot.val from block_address_div slot bit]
  exact congrArg _ (Fin.ext (block_address_mod slot bit))

/-- Read a coefficient polynomial of an atom through the two ordinary block indices. -/
theorem chartSubstitutionInputs_coeff {q n : ℕ} (coefficients : ℕ → ℕ → (Word q)[X])
    (coordinate : ℕ → (Word q)[X]) (row term : Fin (2 ^ q)) (bit : Fin (2 ^ q * 2 ^ q)) :
    (chartSubstitutionSource q n).contents (chartSubstitutionInputs coefficients coordinate) 0
      ((row.val * 2 ^ q + term.val) * (2 ^ q * 2 ^ q) + bit.val) =
        polynomialPrefixBits (coefficients row.val term.val) bit := by
  have hi := block_address_lt row term
  let slot : Fin (2 ^ q * 2 ^ q + (n + 1)) := ⟨_, hi.trans_le (Nat.le_add_right _ _)⟩
  change (chartSubstitutionSource q n).contents _ 0
    (slot.val * (2 ^ q * 2 ^ q) + bit.val) = _
  rw [chartSubstitutionInputs_block, chartInputPolynomial, ite_eq_left hi]
  rw [show slot.val / 2 ^ q = row.val from block_address_div row term,
    show slot.val % 2 ^ q = term.val from block_address_mod row term]

/-- Read a coordinate polynomial from the tail shared by all atoms. -/
theorem chartSubstitutionInputs_coord {q n : ℕ} (coefficients : ℕ → ℕ → (Word q)[X])
    (coordinate : ℕ → (Word q)[X]) (c : Fin (n + 1)) (bit : Fin (2 ^ q * 2 ^ q)) :
    (chartSubstitutionSource q n).contents (chartSubstitutionInputs coefficients coordinate) 0
      ((2 ^ q * 2 ^ q + c.val) * (2 ^ q * 2 ^ q) + bit.val) =
        polynomialPrefixBits (coordinate c.val) bit := by
  let slot : Fin (2 ^ q * 2 ^ q + (n + 1)) := ⟨_, Nat.add_lt_add_left c.isLt _⟩
  change (chartSubstitutionSource q n).contents _ 0 (slot.val * (2 ^ q * 2 ^ q) + bit.val) = _
  rw [chartSubstitutionInputs_block, chartInputPolynomial,
    ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _))]
  change polynomialPrefixBits (coordinate (2 ^ q * 2 ^ q + c.val - 2 ^ q * 2 ^ q)) bit = _
  rw [Nat.add_sub_cancel_left]

end RelativizedClasses
