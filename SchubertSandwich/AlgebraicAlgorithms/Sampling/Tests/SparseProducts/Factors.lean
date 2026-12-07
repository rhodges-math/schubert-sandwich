import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.SparseProducts.Routing
import SchubertSandwich.AlgebraicAlgorithms.Algebra.RectangularPowerFactors
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Polynomials.TruncatedPolynomialPower

/-! # Exact operands for the sparse polynomial products -/

namespace RelativizedClasses

open PolynomialSystems
open scoped Polynomial BigOperators

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- Read one sparse word in the same coordinate-first order as its numeric digits. -/
def samplingSparseWord (m D : ℕ) (i : Fin (sparseSturmQueryCount m D)) :
    Fin (sparseSturmSupport D) → TernaryQuerySlot m :=
  let O := sparseTernaryQueryOrdinal m (sparseSturmSupport D)
  O.index.symm (i.cast (sparseTernaryQueryOrdinal_size m (sparseSturmSupport D)).symm)

private theorem samplingSparseWord_digit {m D : ℕ} (i : Fin (sparseSturmQueryCount m D))
    (j : Fin (sparseSturmSupport D)) :
    sparseTernaryNumericDigit m (sparseSturmSupport D) i.val j.val =
      sparseTernarySlotDigit (samplingSparseWord m D i j) :=
  sparseTernaryNumericDigit_decode (i.cast (sparseTernaryQueryOrdinal_size m (sparseSturmSupport
    D)).symm) j

private theorem samplingSparseSlotAddr {m : ℕ} (i : Fin m) (flag : Bool) :
    (sparseTernarySlotDigit (some (i, flag)) - 1) / 2 = i.val := by
  let b : Fin 2 := ⟨flag.toNat, by cases flag <;> decide⟩
  have h : sparseTernarySlotDigit (some (i, flag)) - 1 = i.val * 2 + b.val := by
    change 1 + 2 * i.val + flag.toNat - 1 = i.val * 2 + flag.toNat
    omega
  rw [h, block_address_div i b]

private theorem samplingSparseSlotCopies {m : ℕ} (i : Fin m) (flag : Bool) :
    samplingSparseCopies (sparseTernarySlotDigit (some (i, flag))) = flag.toNat + 1 := by
  let b : Fin 2 := ⟨flag.toNat, by cases flag <;> decide⟩
  have h : sparseTernarySlotDigit (some (i, flag)) - 1 = i.val * 2 + b.val := by
    change 1 + 2 * i.val + flag.toNat - 1 = i.val * 2 + flag.toNat
    omega
  have hPositive : sparseTernarySlotDigit (some (i, flag)) ≠ 0 := by
    change 1 + 2 * i.val + flag.toNat ≠ 0
    omega
  rw [samplingSparseCopies, ite_eq_right hPositive, h, block_address_mod i b]

private noncomputable def samplingSparseSlotPolynomial {q m K : ℕ}
    (tests : Fin m → (Word q)[X]) (word : Fin K → TernaryQuerySlot m) (slot : ℕ) : (Word q)[X] :=
  if h : slot < K then (word ⟨slot, h⟩).elim 1 (fun p => tests p.1) else 1

private def samplingSparseSlotPower {m K : ℕ} (word : Fin K → TernaryQuerySlot m) (slot : ℕ) : ℕ :=
  if h : slot < K then (word ⟨slot, h⟩).elim 0 (fun p => p.2.toNat + 1) else 0

/-- The product circuit has two factor positions per sparse word entry. -/
noncomputable def samplingSparseFactorPolynomial {q m D : ℕ} (tests : Fin m → (Word q)[X])
    (query : Fin (sparseSturmQueryCount m D)) (slot : ℕ) : (Word q)[X] :=
  let w := samplingSparseWord m D query
  rectangularPowerFactor (sparseSturmSupport D) 2
    (samplingSparseSlotPolynomial tests w) (samplingSparseSlotPower w) slot

/-- The physical factor is the correct source test or the multiplicative identity. -/
theorem samplingSparseMomentFactor_bit {q t m D : ℕ} (test : ℕ → ℕ → AddressedGate)
    (read : ℕ → Bool) (tests : Fin m → (Word q)[X])
    (hTest : ∀ (i : Fin m) (bit : Fin (2 ^ q * 2 ^ q)),
      (test i.val bit.val).eval read = polynomialPrefixBits (tests i) bit)
    (query : Fin (sparseSturmQueryCount m D)) (factor : Fin (2 ^ t)) (bit : Fin (2 ^ q * 2 ^ q)) :
    (samplingSparseMomentFactor m D test query.val factor.val bit.val).eval read =
      polynomialPrefixBits (samplingSparseFactorPolynomial tests query factor.val) bit := by
  let K := sparseSturmSupport D
  let w := samplingSparseWord m D query
  change (samplingSparseMomentFactor m D test query.val factor.val bit.val).eval read =
    polynomialPrefixBits (rectangularPowerFactor K 2
      (samplingSparseSlotPolynomial tests w) (samplingSparseSlotPower w) factor.val) bit
  by_cases hf : factor.val < K * 2
  · have hs : factor.val / 2 < K := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr hf
    let slot : Fin K := ⟨factor.val / 2, hs⟩
    have hDigit : sparseTernaryNumericDigit m K query.val (factor.val / 2) =
        sparseTernarySlotDigit (w slot) := samplingSparseWord_digit query slot
    have hClip : min (sparseSturmSupport D) (factor.val / 2) = factor.val / 2 := min_eq_right hs.le
    have hPower : samplingSparseSlotPower w (factor.val / 2) =
        (w slot).elim 0 (fun p => p.2.toNat + 1) := by
      unfold samplingSparseSlotPower
      rw [dite_eq_left hs]
    have hValue : samplingSparseSlotPolynomial tests w (factor.val / 2) =
        (w slot).elim 1 (fun p => tests p.1) := by
      unfold samplingSparseSlotPolynomial
      rw [dite_eq_left hs]
    rw [samplingSparseMomentFactor, hClip, hDigit, rectangularPowerFactor, hPower, hValue]
    have hRange : factor.val < sparseSturmSupport D * 2 := hf
    simp only [hRange, hf, true_and]
    rcases hword : w slot with _ | ⟨i, flag⟩
    · simp [samplingSparseCopies, sparseTernarySlotDigit, AddressedGate.eval,
      polynomialPrefixBits_one]
    · simp only [Option.elim, samplingSparseSlotAddr, samplingSparseSlotCopies]
      change (if factor.val % 2 < flag.toNat + 1 then test i.val bit.val
        else AddressedGate.constant (decide (bit.val = 0))).eval read =
          polynomialPrefixBits (if factor.val % 2 < flag.toNat + 1 then tests i else 1) bit
      by_cases h : factor.val % 2 < flag.toNat + 1
      · rw [ite_eq_left h, ite_eq_left h]
        exact hTest i bit
      · rw [ite_eq_right h, ite_eq_right h, AddressedGate.eval, polynomialPrefixBits_one]
  · have hRange : ¬ factor.val < sparseSturmSupport D * 2 := hf
    simp [samplingSparseMomentFactor, rectangularPowerFactor, hRange, hf, AddressedGate.eval,
      polynomialPrefixBits_one]

/-- Multiplying the padded factors gives the sparse word's polynomial product. -/
theorem samplingSparseFactorPolynomial_prod {q t m D : ℕ}
    (tests : Fin m → (Word q)[X]) (query : Fin (sparseSturmQueryCount m D))
    (hFit : sparseSturmSupport D * 2 ≤ 2 ^ t) :
    (∏ j ∈ Finset.range (2 ^ t), samplingSparseFactorPolynomial tests query j) =
      sparseTernaryQueryProduct tests (samplingSparseWord m D query) := by
  let w := samplingSparseWord m D query
  have hPower (i : ℕ) (hi : i < sparseSturmSupport D) : samplingSparseSlotPower w i ≤ 2 := by
    rw [samplingSparseSlotPower, dite_eq_left hi]
    rcases w ⟨i, hi⟩ with _ | ⟨_, flag⟩
    · exact Nat.zero_le _
    · cases flag <;> simp [Option.elim, Bool.toNat]
  change (∏ j ∈ Finset.range (2 ^ t), rectangularPowerFactor (sparseSturmSupport D) 2
    (samplingSparseSlotPolynomial tests w) (samplingSparseSlotPower w) j) = _
  rw [rectangularPowerFactor_prod hFit _ _ hPower, sparseTernaryQueryProduct]
  apply Finset.prod_congr rfl
  intro i _
  rw [samplingSparseSlotPolynomial, samplingSparseSlotPower, dite_eq_left i.isLt,
    dite_eq_left i.isLt]
  change ((w i).elim 1 (fun p => tests p.1)) ^ ((w i).elim 0 (fun p => p.2.toNat + 1)) =
    sparseTernarySlotFactor tests (w i)
  rcases w i with _ | ⟨j, flag⟩
  · simp [sparseTernarySlotFactor]
  · cases flag <;> simp [sparseTernarySlotFactor, Bool.toNat]

end RelativizedClasses
