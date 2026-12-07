import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.OuterPencil.Monomial
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.OuterPencil.Bank

/-! # Exact addressed arguments of an outer gradient equation -/

namespace RelativizedClasses

open PolynomialSystems

variable {n b : ℕ}

/-- Gradient equation first, spatial exponent second, flattened parameter exponent last. -/
noncomputable def outerPencilEquationPosition (q B : ℕ) (j : Fin n) (e : Fin n →₀ ℕ)
    (t : Option (Fin n) →₀ ℕ) (outer inner : ℕ) (u : Fin b →₀ ℕ) : ℕ :=
  (j.val * B ^ n + radixExponent B e) * 2 ^ q + radixExponent B (resultantFlatExponent t
    outer inner u)

/-- A well-formed derivative coordinate and exponent tuple give a position in the outer pencil
bank. -/
theorem outerPencilEquationPosition_lt {q B outer inner : ℕ} (hB : 1 < B)
    (hCap : B ^ (n + 1 + (b + 2)) ≤ 2 ^ q) (j : Fin n) (e : Fin n →₀ ℕ)
    (t : Option (Fin n) →₀ ℕ) (u : Fin b →₀ ℕ)
    (he : ∀ i, e i < B) (ht : ∀ i, t i < B) (ho : outer < B) (hi : inner < B) (hu : ∀ i, u i < B) :
    outerPencilEquationPosition q B j e t outer inner u < outerPencilWords q n B := by
  let s : Fin (B ^ n) := ⟨radixExponent B e, radixExponent_lt hB e he⟩
  let r : Fin (n * B ^ n) := ⟨j.val * B ^ n + s.val, block_address_lt j s⟩
  let E := resultantFlatExponent t outer inner u
  let p : Fin (2 ^ q) := ⟨radixExponent B E,
    (radixExponent_lt hB E (resultantFlatExponent_digits ht ho hi hu)).trans_le hCap⟩
  exact block_address_lt r p

/-- The surviving positions are the two outer coefficients with an in-range shifted exponent. -/
theorem outerPencilAddress_of_exponents {q B outer inner : ℕ} (hB : 1 < B)
    (hCap : B ^ (n + 1 + (b + 2)) ≤ 2 ^ q) (j : Fin n) (e : Fin n →₀ ℕ)
    (t : Option (Fin n) →₀ ℕ) (u : Fin b →₀ ℕ)
    (he : ∀ i, e i < B) (ht : ∀ i, t i < B) (ho : outer < B) (hi : inner < B) (hu : ∀ i, u i < B) :
    let f := e + Finsupp.single j 1
    let position := outerPencilEquationPosition q B j e t outer inner u
    outerPencilAddress q n B position =
      { equation := j.val, outer, inner, shiftedSpatial := radixExponent B f,
        degreeFactor := e j + 1,
        priorIndex := inner + B * (radixExponent B f + B ^ n * radixExponent B u),
        active := decide (t = 0 ∧ outer < 2 ∧ e j + 1 < B) } := by
  intro f position
  let E := resultantFlatExponent t outer inner u
  let l := linearRadixWeight B t
  let s : Fin (B ^ n) := ⟨radixExponent B e, radixExponent_lt hB e he⟩
  let p := outerPencilParameter n B l outer inner (radixExponent B u)
  have hp : radixExponent B E = p := resultantFlatExponent_address B outer inner t u
  have hpl : p < 2 ^ q := hp ▸
    (radixExponent_lt hB E (resultantFlatExponent_digits ht ho hi hu)).trans_le hCap
  have hpos : position = (j.val * B ^ n + s.val) * 2 ^ q + p := by
    exact congrArg (fun a => (j.val * B ^ n + s.val) * 2 ^ q + a) hp
  have h := outerPencilAddress_at hB j s l outer inner (radixExponent B u)
    (linearRadixWeight_lt hB t ht) ho hi hpl
  dsimp only at h
  rw [hpos, h, ← shiftedSpatial_radix, radixExponent_digit (Nat.zero_lt_of_lt hB) e he]
  change _ = _
  have hLin := linearRadixWeight_eq_zero (by omega : 0 < B) t
  have hSmall : B ^ (n + b + 1) ≤ 2 ^ q :=
    (Nat.pow_le_pow_right (by omega) (by omega : n + b + 1 ≤ n + 1 + (b + 2))).trans hCap
  have hPrior : e j + 1 < B → inner + B * (radixExponent B f + B ^ n * radixExponent B u) <
    2 ^ q := by
    intro hh
    rw [show radixExponent B f = radixExponent B e + B ^ j.val from shiftedSpatial_radix B e j]
    exact priorStationarityAddress_lt hB hSmall e j u he hh hi hu
  congr 1
  rw [decide_eq_decide]
  exact ⟨fun h => ⟨hLin.mp h.1, h.2.1, h.2.2.1⟩,
    fun h => ⟨hLin.mpr h.1, h.2.1, h.2.2, hPrior h.2.2⟩⟩

end RelativizedClasses
