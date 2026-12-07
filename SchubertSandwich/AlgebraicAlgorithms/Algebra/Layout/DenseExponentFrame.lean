import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.Exponent
import SchubertSandwich.PolynomialSystems.Elimination.ResultantMatrixAddresses

/-! # Dense addresses for truncated exponent vectors -/

namespace PolynomialSystems

variable {n : ℕ}

/-- The coefficient at an address has one digit for each variable. -/
def exponentAtAddress (base address : ℕ) : Fin n →₀ ℕ :=
  let digit (i : Fin n) := address / base ^ i.val % base
  ⟨Finset.univ.filter (fun i => digit i ≠ 0), digit, fun i => by simp⟩

/-- Read one exponent digit by dividing its address by the positional power and taking the
remainder. -/
theorem exponentAtAddress_apply (base address : ℕ) (i : Fin n) :
    exponentAtAddress base address i = address / base ^ i.val % base := rfl

/-- Every decoded exponent digit is smaller than the positive radix. -/
theorem exponentAtAddress_lt {base : ℕ} (hb : 0 < base) (address : ℕ) (i : Fin n) :
    exponentAtAddress base address i < base := Nat.mod_lt _ hb

/-- Decoding the address of a bounded exponent recovers every coordinate. -/
theorem exponentAtAddress_radixExponent {base : ℕ} (hb : 0 < base) (e : Fin n →₀ ℕ)
    (he : ∀ i, e i < base) : exponentAtAddress base (radixExponent base e) = e := by
  ext i
  exact radixExponent_digit hb e he i

private theorem boundedExponent_radixExponent_bijective {base : ℕ} (hb : 1 < base) :
    Function.Bijective (fun e : BoundedExponent (fun _ : Fin n => base) =>
      (⟨radixExponent base e.val, radixExponent_lt hb e.val e.property⟩ : Fin (base ^ n))) := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  constructor
  · intro a b h
    exact Subtype.ext (radixExponent_injective hb a.property b.property (congrArg Fin.val h))
  · rw [card_boundedExponent, Fintype.card_fin, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Re-encoding the decoded digits returns the original dense address. -/
theorem radixExponent_exponentAtAddress {base : ℕ} (hb : 1 < base) (j : Fin (base ^ n)) :
    radixExponent base (exponentAtAddress (n := n) base j.val) = j.val := by
  obtain ⟨e, h⟩ := (boundedExponent_radixExponent_bijective (n := n) hb).2 j
  have hd : radixExponent base e.val = j.val := congrArg Fin.val h
  rw [← hd, exponentAtAddress_radixExponent (by omega) _ e.property]

/-- Total degree is evaluated directly from the digits of the address. -/
def exponentAddressDegree (n base address : ℕ) : ℕ :=
  ∑ i : Fin n, address / base ^ i.val % base

/-- The degree associated with an address is the sum of its decoded exponent digits. -/
theorem exponentAddressDegree_eq (base address : ℕ) :
    exponentAddressDegree n base address = (exponentAtAddress (n := n) base address).sum
      (fun _ a => a) := by
  symm
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  rfl

/-- Every degree-truncated exponent has coordinates bounded by its total degree. -/
theorem truncatedExponent_coordinate_le {D : ℕ} (e : TruncatedExponent (Fin n) D) (i : Fin n) :
    e.val i ≤ D := by
  have h := e.property
  change e.val.sum (fun _ a => a) ≤ D at h
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h

/-- Decode a dense monomial whose coordinate sum fits the truncation. -/
def truncatedExponentAtAddress {base D : ℕ} (j : ℕ) (hj : exponentAddressDegree n base j ≤ D) :
    TruncatedExponent (Fin n) D :=
  ⟨exponentAtAddress base j, by
    change (exponentAtAddress (n := n) base j).sum (fun _ a => a) ≤ D
    rw [← exponentAddressDegree_eq]
    exact hj⟩

/-- The active matrix addresses are exactly the monomials in the total-degree basis. -/
noncomputable def truncatedExponentAddresses {base D : ℕ} (hb : 1 < base) (hD : D < base) :
    TruncatedExponent (Fin n) D ≃ {j : Fin (base ^ n) // exponentAddressDegree n base j.val
      ≤ D} where
  toFun e :=
    let hd := fun i => (truncatedExponent_coordinate_le e i).trans_lt hD
    ⟨⟨radixExponent base e.val, radixExponent_lt hb e.val hd⟩, by
      rw [exponentAddressDegree_eq, exponentAtAddress_radixExponent (by omega) _ hd]
      exact e.property⟩
  invFun j := truncatedExponentAtAddress j.val.val j.property
  left_inv e := Subtype.ext (exponentAtAddress_radixExponent (by omega) _
    (fun i => (truncatedExponent_coordinate_le e i).trans_lt hD))
  right_inv j := Subtype.ext (Fin.ext (radixExponent_exponentAtAddress hb j.val))

end PolynomialSystems
