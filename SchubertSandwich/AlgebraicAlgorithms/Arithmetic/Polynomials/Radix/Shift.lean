import SchubertSandwich.AlgebraicAlgorithms.Algebra.Layout.DenseExponentFrame

/-! # Radix addresses of sums and monomial shifts -/

namespace PolynomialSystems

variable {n : ℕ}

private theorem radixExponent_finSum (base : ℕ) (e : Fin n →₀ ℕ) :
    radixExponent base e = ∑ i, e i * base ^ i.val := by
  rw [radixExponent_eq_sum]
  exact Finsupp.sum_fintype e (fun i k => k * base ^ i.val) (fun _ => Nat.zero_mul _)

/-- Radix addresses add when the exponent vectors are added coordinatewise. -/
theorem radixExponent_add (base : ℕ) (e f : Fin n →₀ ℕ) :
    radixExponent base (e + f) = radixExponent base e + radixExponent base f := by
  simp only [radixExponent_finSum, Finsupp.add_apply, Nat.add_mul, Finset.sum_add_distrib]

/-- Subtracting a dominated exponent vector subtracts its radix address. -/
theorem radixExponent_sub (base : ℕ) {e f : Fin n →₀ ℕ} (h : f ≤ e) :
    radixExponent base (e - f) = radixExponent base e - radixExponent base f := by
  have he := congrArg (radixExponent base) (tsub_add_cancel_of_le h)
  rw [radixExponent_add] at he
  omega

/-- A one-coordinate exponent has address equal to that digit times its positional power. -/
theorem radixExponent_single (base : ℕ) (i : Fin n) (d : ℕ) :
    radixExponent base (Finsupp.single i d) = d * base ^ i.val := by
  rw [radixExponent_eq_sum]
  exact Finsupp.sum_single_index (h := fun (j : Fin n) (k : ℕ) => k * base ^ j.val)
    (Nat.zero_mul _)

/-- Address subtraction decodes to coordinatewise subtraction when every subtracted digit fits. -/
theorem exponentAtAddress_sub {base : ℕ} (hb : 1 < base) (row col : Fin (base ^ n))
    (h : exponentAtAddress (n := n) base col.val ≤ exponentAtAddress (n := n) base row.val) :
    exponentAtAddress (n := n) base (row.val - col.val) =
      exponentAtAddress (n := n) base row.val - exponentAtAddress (n := n) base col.val := by
  let r := exponentAtAddress (n := n) base row.val
  let c := exponentAtAddress (n := n) base col.val
  have he : radixExponent base (r - c) = row.val - col.val := by
    rw [radixExponent_sub base h, radixExponent_exponentAtAddress hb,
      radixExponent_exponentAtAddress hb]
  rw [← he]
  exact exponentAtAddress_radixExponent (by omega) _ (fun i =>
    (Nat.sub_le _ _).trans_lt (exponentAtAddress_lt (by omega) _ i))

/-- Subtract a single pivot digit by subtracting its weighted contribution from the address. -/
theorem exponentAtAddress_sub_pivot {base : ℕ} (hb : 1 < base) (col : Fin (base ^ n)) (i : Fin n)
    {d : ℕ} (hd : d ≤ exponentAtAddress (n := n) base col.val i) :
    exponentAtAddress (n := n) base (col.val - d * base ^ i.val) =
      exponentAtAddress (n := n) base col.val - Finsupp.single i d := by
  let c := exponentAtAddress (n := n) base col.val
  have hle : Finsupp.single i d ≤ c := Finsupp.single_le_iff.mpr hd
  have he : radixExponent base (c - Finsupp.single i d) = col.val - d * base ^ i.val := by
    rw [radixExponent_sub base hle, radixExponent_exponentAtAddress hb, radixExponent_single]
  rw [← he]
  exact exponentAtAddress_radixExponent (by omega) _ (fun i =>
    (Nat.sub_le _ _).trans_lt (exponentAtAddress_lt (by omega) _ i))

end PolynomialSystems
