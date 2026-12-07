import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.EntryRouter
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.MatrixWord
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Complex.Gaussian.PolynomialPower

/-! # Coefficient packing for the dense affine resultant matrix -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

/-- A coefficient contains one word for each parameter-exponent address.
The equation coefficients occur first, followed by the affine linear form. -/
noncomputable def resultantCoefficientBits {n parameters q : ℕ} (base parameterBase : ℕ)
    (f : Fin n → MvPolynomial (Fin n) (MvPolynomial (Fin parameters) ℤ))
    (u : Option (Fin n) → MvPolynomial (Fin parameters) ℤ) (wire : ℕ) : Bool :=
  let W := 2 ^ q * 2 ^ q
  let N := base ^ n
  let i := wire / (N * W)
  let e := exponentAtAddress (n := n) base (wire / W % N)
  let p := if h : i < n then (f ⟨i, h⟩).coeff e else (resultantLinear u).coeff e
  polynomialPrefixBits (radixWordPolynomial parameterBase p)
    ⟨wire % W, Nat.mod_lt _ (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))⟩

private theorem resultantEquation_source {n base d : ℕ} (i j : Fin (base ^ n))
    (a c : ℕ) (h : resultantEntryAddress n base d i.val j.val = .equation a c) :
    a < n ∧ c < base ^ n := by
  classical
  dsimp only [resultantEntryAddress] at h
  split_ifs at h
  cases h
  exact ⟨by assumption, (Nat.sub_le _ _).trans_lt i.isLt⟩

private theorem resultantLinear_source {n base d : ℕ} (i j : Fin (base ^ n))
    (c : ℕ) (h : resultantEntryAddress n base d i.val j.val = .linear c) :
    c < base ^ n := by
  classical
  dsimp only [resultantEntryAddress] at h
  split_ifs at h
  cases h
  exact (Nat.sub_le _ _).trans_lt i.isLt

/-- Every copy reads from the finite equation and affine-linear-form registers. -/
theorem resultantEntryGate_copy_lt {n base d W : ℕ} (i j : Fin (base ^ n)) (bit : Fin W)
    {address : ℕ} (h : resultantEntryGate n base d W i.val j.val bit.val = .copy address) :
    address < (n + 1) * base ^ n * W := by
  unfold resultantEntryGate at h
  cases hEntry : resultantEntryAddress n base d i.val j.val with
  | zero => simp only [hEntry, reduceCtorEq] at h
  | one => simp only [hEntry, reduceCtorEq] at h
  | equation a c =>
    obtain ⟨ha, hc⟩ := resultantEquation_source i j a c hEntry
    simp only [hEntry, AddressedGate.copy.injEq] at h
    rw [← h]
    let idx : Fin ((n + 1) * base ^ n) :=
      ⟨a * base ^ n + c, block_address_lt (⟨a, ha.trans (Nat.lt_succ_self n)⟩ : Fin
        (n + 1)) ⟨c, hc⟩⟩
    exact block_address_lt idx bit
  | linear c =>
    have hc := resultantLinear_source i j c hEntry
    simp only [hEntry, AddressedGate.copy.injEq] at h
    rw [← h]
    let idx : Fin ((n + 1) * base ^ n) :=
      ⟨n * base ^ n + c, block_address_lt (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ⟨c, hc⟩⟩
    exact block_address_lt idx bit

/-- A coefficient block is selected by its equation and spatial exponent addresses. -/
theorem resultantCoefficientBits_at {n parameters q : ℕ} (base parameterBase : ℕ)
    (hN : 0 < base ^ n)
    (f : Fin n → MvPolynomial (Fin n) (MvPolynomial (Fin parameters) ℤ))
    (u : Option (Fin n) → MvPolynomial (Fin parameters) ℤ)
    (i coefficient : ℕ) (hc : coefficient < base ^ n) (bit : Fin (2 ^ q * 2 ^ q)) :
    resultantCoefficientBits (q := q) base parameterBase f u
        ((i * base ^ n + coefficient) * (2 ^ q * 2 ^ q) + bit.val) =
      polynomialPrefixBits (radixWordPolynomial parameterBase
        (if h : i < n then
          (f ⟨i, h⟩).coeff (exponentAtAddress base coefficient)
        else (resultantLinear u).coeff (exponentAtAddress base coefficient))) bit := by
  let W := 2 ^ q * 2 ^ q
  let N := base ^ n
  let a := (i * N + coefficient) * W + bit.val
  have hW : 0 < W := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have hdiv : a / W = i * N + coefficient := by
    dsimp [a]
    rw [Nat.mul_comm (i * N + coefficient), Nat.mul_add_div hW, Nat.div_eq_of_lt bit.isLt,
      Nat.add_zero]
  have hrem : a % W = bit.val := by
    dsimp [a]
    rw [Nat.mul_comm (i * N + coefficient), Nat.mul_add_mod, Nat.mod_eq_of_lt bit.isLt]
  have hx : a / (N * W) = i := by
    rw [Nat.mul_comm N W, ← Nat.div_div_eq_div_mul, hdiv, Nat.mul_comm i N,
      Nat.mul_add_div hN, Nat.div_eq_of_lt hc, Nat.add_zero]
  have hy : a / W % N = coefficient := by
    rw [hdiv, Nat.mul_comm i N, Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  unfold resultantCoefficientBits
  change polynomialPrefixBits (radixWordPolynomial parameterBase
    (if h : a / (N * W) < n then
      (f ⟨a / (N * W), h⟩).coeff (exponentAtAddress base (a / W % N))
    else (resultantLinear u).coeff (exponentAtAddress base (a / W % N)))) _ = _
  rw [hx, hy]
  exact congrArg _ (Fin.ext hrem)

/-- A polynomial stored in one entry block agrees with the algebraic entry
after ordering the spatial monomials by their radix addresses. -/
theorem resultantEntryGate_eval {n base parameters q : ℕ} (hb : 1 < base)
    (parameterBase d : ℕ)
    (f : Fin n → MvPolynomial (Fin n) (MvPolynomial (Fin parameters) ℤ))
    (u : Option (Fin n) → MvPolynomial (Fin parameters) ℤ)
    (i j : Fin (base ^ n)) (bit : Fin (2 ^ q * 2 ^ q)) :
    (resultantEntryGate n base d (2 ^ q * 2 ^ q) i.val j.val bit.val).eval
        (resultantCoefficientBits (q := q) base parameterBase f u) =
      polynomialPrefixBits (radixWordPolynomial parameterBase
        (paddedAffineResultantMatrix base f d u i j)) bit := by
  classical
  rw [← resultantEntryAddress_read hb f d u i j]
  have hN : 0 < base ^ n := Nat.pow_pos (by omega)
  unfold resultantEntryGate
  cases h : resultantEntryAddress n base d i.val j.val with
  | zero =>
    simpa only [AddressedGate.eval, ResultantEntryAddress.read, radixWordPolynomial, map_zero,
      Polynomial.map_zero] using
      (polynomialPrefixBits_zero bit).symm
  | one =>
    simpa only [AddressedGate.eval, ResultantEntryAddress.read, radixWordPolynomial, map_one,
      Polynomial.map_one] using
      (polynomialPrefixBits_one bit).symm
  | equation a c =>
    obtain ⟨ha, hc⟩ := resultantEquation_source i j a c h
    simpa only [AddressedGate.eval, ResultantEntryAddress.read, dite_eq_left ha] using
      resultantCoefficientBits_at base parameterBase hN f u a c hc bit
  | linear c =>
    have hc := resultantLinear_source i j c h
    simpa only [AddressedGate.eval, ResultantEntryAddress.read, dite_eq_right (lt_irrefl n)] using
      resultantCoefficientBits_at base parameterBase hN f u n c hc bit

/-- Equal source banks on their finite storage give equal entry bits. -/
theorem resultantEntryGate_congr {n base d W : ℕ} (i j : Fin (base ^ n)) (bit : Fin W)
    (x y : ℕ → Bool) (h : ∀ k < (n + 1) * base ^ n * W, x k = y k) :
    (resultantEntryGate n base d W i.val j.val bit.val).eval x =
      (resultantEntryGate n base d W i.val j.val bit.val).eval y := by
  cases hEntry : resultantEntryAddress n base d i.val j.val with
  | zero => simp only [resultantEntryGate, hEntry, AddressedGate.eval]
  | one => simp only [resultantEntryGate, hEntry, AddressedGate.eval]
  | equation a c =>
    let k := (a * base ^ n + c) * W + bit.val
    have hGate : resultantEntryGate n base d W i.val j.val bit.val = .copy k := by
      simp only [resultantEntryGate, hEntry, k]
    rw [hGate]
    exact h k (resultantEntryGate_copy_lt i j bit hGate)
  | linear c =>
    let k := (n * base ^ n + c) * W + bit.val
    have hGate : resultantEntryGate n base d W i.val j.val bit.val = .copy k := by
      simp only [resultantEntryGate, hEntry, k]
    rw [hGate]
    exact h k (resultantEntryGate_copy_lt i j bit hGate)

end RelativizedClasses
