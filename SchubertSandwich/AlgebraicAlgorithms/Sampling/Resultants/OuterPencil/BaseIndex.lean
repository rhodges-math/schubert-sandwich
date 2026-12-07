import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.OuterPencil.EquationAddress

/-! # The retained base exponent after the two deformation digits -/

namespace RelativizedClasses

open PolynomialSystems

variable {n b : ℕ}

/-- Discarding the spatial and pencil digits recovers the base exponent address. -/
theorem outerPencilPosition_baseIndex {q B outer inner : ℕ} (hB : 1 < B)
    (hCap : B ^ (n + 1 + (b + 2)) ≤ 2 ^ q) (j : Fin n) (e : Fin n →₀ ℕ)
    (t : Option (Fin n) →₀ ℕ) (u : Fin b →₀ ℕ)
    (he : ∀ i, e i < B) (ht : ∀ i, t i < B) (ho : outer < B) (hi : inner < B) (hu : ∀ i, u i < B) :
    outerPencilEquationPosition q B j e t outer inner u % (2 ^ q) / B ^ (n + 1) / B / B =
      radixExponent B u := by
  let s : Fin (B ^ n) := ⟨radixExponent B e, radixExponent_lt hB e he⟩
  let r : Fin (n * B ^ n) := ⟨j.val * B ^ n + s.val, block_address_lt j s⟩
  let E := resultantFlatExponent t outer inner u
  let p : Fin (2 ^ q) := ⟨radixExponent B E,
    (radixExponent_lt hB E (resultantFlatExponent_digits ht ho hi hu)).trans_le hCap⟩
  rw [show outerPencilEquationPosition q B j e t outer inner u % (2 ^ q) = p.val from
    block_address_mod r p]
  change radixExponent B E / B ^ (n + 1) / B / B = _
  rw [show radixExponent B E = linearRadixWeight B t + B ^ (n + 1) *
    (outer + B * (inner + B * radixExponent B u)) from resultantFlatExponent_address B
      outer inner t u]
  have hL : 0 < B ^ (n + 1) := Nat.pow_pos (by omega)
  have h : 0 < B := by omega
  rw [Nat.add_mul_div_left _ _ hL, Nat.div_eq_of_lt (linearRadixWeight_lt hB t ht), zero_add,
    Nat.add_mul_div_left _ _ h, Nat.div_eq_of_lt ho, zero_add,
    Nat.add_mul_div_left _ _ h, Nat.div_eq_of_lt hi, zero_add]

end RelativizedClasses
