import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.FlattenResultant
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.CoefficientBits
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.NatSum
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.Shift
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Word.PowerLayout

/-! # Sparse linear-form literals for the flattened resultant -/

namespace PolynomialSystems

open MvPolynomial

variable {n : ℕ} {A : Type*} [CommRing A]

/-- The linear coordinate labels occupy the first `n + 1` radix digits. -/
theorem resultantLinearVariable_val (n b : ℕ) (i : Option (Fin n)) :
    (resultantVariableOrder n b (.inl i)).val = (liftCoordinateEquiv n i).val := by
  cases i <;> rfl

/-- Reading the constant monomial gives the first linear-form coefficient. -/
theorem coeff_resultantLinear_zero (u : Option (Fin n) → A) :
    (resultantLinear u).coeff 0 = u none := by
  classical
  rw [coeff_resultantLinear, ite_eq_left rfl]
  have h (i : Fin n) : Finsupp.single i (1 : ℕ) ≠ 0 := by simp
  simp only [h, ite_false, Finset.sum_const_zero, add_zero]

/-- A single spatial coordinate reads the corresponding linear-form coefficient. -/
theorem coeff_resultantLinear_single
    (u : Option (Fin n) → A) (i : Fin n) :
    (resultantLinear u).coeff (Finsupp.single i 1) = u (some i) := by
  classical
  rw [coeff_resultantLinear]
  have h : Finsupp.single i (1 : ℕ) ≠ 0 := by simp
  simp only [Ne.symm h, Finsupp.single_left_inj Nat.one_ne_zero, ite_false, zero_add]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- All other spatial exponents of the linear form have zero coefficient. -/
theorem coeff_resultantLinear_other
    (u : Option (Fin n) → A) (e : Fin n →₀ ℕ)
    (h : e ≠ 0) (h' : ∀ i, e ≠ Finsupp.single i 1) : (resultantLinear u).coeff e = 0 := by
  rw [coeff_resultantLinear]
  have hs (i : Fin n) : Finsupp.single i (1 : ℕ) ≠ e := Ne.symm (h' i)
  simp only [Ne.symm h, hs, ite_false, Finset.sum_const_zero, add_zero]

end PolynomialSystems

namespace RelativizedClasses

open Complexity PolynomialSystems Encodings MvPolynomial

/-- A linear entry is one at its reserved parameter exponent and zero elsewhere. -/
def resultantLinearLiteral (n spatialBase base spatial param bit : ℕ) : Bool :=
  decide (bit = 0 ∧ ((spatial = 0 ∧ param = 1) ∨
    ∃ i < n, spatial = spatialBase ^ i ∧ param = base ^ (i + 1)))

/-- The sparse literal can be addressed without evaluating any polynomial. -/
theorem resultantLinearLiteral_directory {n spatialBase base spatial param bit : List Bool → ℕ}
    (hn : UnaryFn n) (hs : DirectoryNat spatialBase) (hb : DirectoryNat base)
    (he : DirectoryNat spatial) (hp : DirectoryNat param) (hi : DirectoryNat bit) :
    DirectoryGate (fun x => .constant (resultantLinearLiteral (n x) (spatialBase x) (base x)
      (spatial x) (param x) (bit x))) := by
  let t := UnaryFn.index
  let test := (he.comp pairFst_mem_FP).eq ((hs.comp pairFst_mem_FP).powUnary t)
  let power := (hp.comp pairFst_mem_FP).eq ((hb.comp pairFst_mem_FP).powUnary (t.add (.const 1)))
  have hex : FPPred (fun x => ∃ i < n x, spatial x = spatialBase x ^ i ∧ param x = base x ^
    (i + 1)) := by
    refine (FPPred.exists_lt hn (test.and power)).of_iff fun x => ?_
    simp only [pairFst_pair, pairSnd_pair, List.length_replicate]
  exact .test ((hi.eq (.constant 0)).and (((he.eq (.constant 0)).and (hp.eq (.constant 1))).or hex))

end RelativizedClasses

/-! # Exact values of the sparse affine linear coefficient bits -/

namespace RelativizedClasses

open Complexity PolynomialSystems MvPolynomial
open scoped Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

private theorem radixExponent_zero_linear (base n : ℕ) :
    radixExponent base (0 : Fin n →₀ ℕ) = 0 := by
  rw [radixExponent_eq_sum, Finsupp.sum_zero_index]

private theorem linearSingle_lt {base n : ℕ} (hb : 1 < base) (j i : Fin n) :
    Finsupp.single j (1 : ℕ) i < base := by
  by_cases h : j = i <;> simp [h, hb, (Nat.zero_lt_one.trans hb)]

private theorem address_zero_iff {base n : ℕ} (hb : 1 < base) (s : Fin (base ^ n)) :
    exponentAtAddress (n := n) base s.val = 0 ↔ s.val = 0 := by
  have he := radixExponent_exponentAtAddress hb s
  have hz := radixExponent_zero_linear base n
  constructor
  · intro h
    rw [← he, h, hz]
  · intro h
    apply radixExponent_injective hb (exponentAtAddress_lt (by omega) _) (fun i => by
      rw [Finsupp.zero_apply]
      omega)
    rw [he, h, hz]

private theorem address_single_iff {base n : ℕ} (hb : 1 < base) (s : Fin (base ^ n)) (j : Fin n) :
    exponentAtAddress (n := n) base s.val = Finsupp.single j 1 ↔ s.val = base ^ j.val := by
  have he := radixExponent_exponentAtAddress hb s
  have hj : radixExponent base (Finsupp.single j 1) = base ^ j.val := by
    rw [radixExponent_single, Nat.one_mul]
  constructor
  · intro h
    rw [← he, h, hj]
  · intro h
    apply radixExponent_injective hb (exponentAtAddress_lt (by omega) _) (linearSingle_lt hb j)
    rw [he, h, hj]

private theorem radixWord_X_linear {q n : ℕ} (base : ℕ) (j : Fin n) :
    radixWordPolynomial (q := q) base (X j : MvPolynomial (Fin n) ℤ) =
      (Polynomial.X : (Word q)[X]) ^ (base ^ j.val) := by
  rw [radixWordPolynomial, radixPolynomial, eval₂Hom_X', Polynomial.map_pow, Polynomial.map_X]

private theorem radixLinearCoeff {q n b spatialBase : ℕ} (hS : 1 < spatialBase)
    (base : ℕ) (s : Fin (spatialBase ^ n)) (parameter : ℕ)
    (u : Option (Fin n) → MvPolynomial (Fin (n + 1 + (b + 2))) ℤ)
    (hu : ∀ i, u i = X (resultantVariableOrder n b (.inl i))) :
    (radixWordPolynomial (q := q) base ((resultantLinear u).coeff (exponentAtAddress spatialBase
      s.val))).coeff
        parameter =
      if (s.val = 0 ∧ parameter = 1) ∨ ∃ i < n, s.val = spatialBase ^ i ∧ parameter = base ^ (i + 1)
      then 1 else 0 := by
  let e := exponentAtAddress (n := n) spatialBase s.val
  have h0 : e = 0 ↔ s.val = 0 := address_zero_iff hS s
  have h1 (i : Fin n) : e = Finsupp.single i 1 ↔ s.val = spatialBase ^ i.val :=
    address_single_iff hS s i
  by_cases hz : e = 0
  · have hs := h0.mp hz
    have hNone : ¬ ∃ i < n, s.val = spatialBase ^ i ∧ parameter = base ^ (i + 1) := by
      rintro ⟨i, _, hi, _⟩
      rw [hs] at hi
      exact (Nat.pow_pos (by omega : 0 < spatialBase)).ne hi
    change (radixWordPolynomial (q := q) base ((resultantLinear u).coeff e)).coeff parameter = _
    rw [hz, coeff_resultantLinear_zero, hu, radixWord_X_linear, Polynomial.coeff_X_pow,
      resultantLinearVariable_val]
    change (if parameter = base ^ 0 then (1 : Word q) else 0) = _
    simp only [pow_zero, and_iff_right hs, or_iff_left hNone]
  · have hs : s.val ≠ 0 := fun h => hz (h0.mpr h)
    by_cases hex : ∃ i : Fin n, e = Finsupp.single i 1
    · obtain ⟨i, hi⟩ := hex
      have hAddress : (∃ j < n, s.val = spatialBase ^ j ∧ parameter = base ^ (j + 1)) ↔
          parameter = base ^ (i.val + 1) := by
        constructor
        · rintro ⟨j, hj, hsj, hpj⟩
          have hE := (h1 ⟨j, hj⟩).mpr hsj
          have hji : (⟨j, hj⟩ : Fin n) = i :=
            (Finsupp.single_left_inj Nat.one_ne_zero).mp (hE.symm.trans hi)
          exact (congrArg (fun k : Fin n => base ^ (k.val + 1)) hji) ▸ hpj
        · intro hp
          exact ⟨i.val, i.isLt, (h1 i).mp hi, hp⟩
      change (radixWordPolynomial (q := q) base ((resultantLinear u).coeff e)).coeff parameter = _
      rw [hi, coeff_resultantLinear_single, hu, radixWord_X_linear, Polynomial.coeff_X_pow,
        resultantLinearVariable_val]
      change (if parameter = base ^ (i.val + 1) then (1 : Word q) else 0) = _
      simp only [hs, false_and, false_or, hAddress]
    · have hNone : ¬ ∃ i < n, s.val = spatialBase ^ i ∧ parameter = base ^ (i + 1) := by
        rintro ⟨i, hi, hsi, _⟩
        exact hex ⟨⟨i, hi⟩, (h1 ⟨i, hi⟩).mpr hsi⟩
      have hN (i : Fin n) : e ≠ Finsupp.single i 1 := fun he => hex ⟨i, he⟩
      change (radixWordPolynomial (q := q) base ((resultantLinear u).coeff e)).coeff parameter = _
      rw [coeff_resultantLinear_other u e hz hN]
      simp only [hs, false_and, false_or, hNone, ite_false, radixWordPolynomial, map_zero,
        Polynomial.map_zero, Polynomial.coeff_zero]

/-- The parameter prefix of a spatial coefficient is the corresponding sparse literal word. -/
theorem resultantLinearLiteral_prefix {q n b spatialBase : ℕ} (hS : 1 < spatialBase)
    (base : ℕ) (s : Fin (spatialBase ^ n)) (parameter bit : Fin (2 ^ q))
    (u : Option (Fin n) → MvPolynomial (Fin (n + 1 + (b + 2))) ℤ)
    (hu : ∀ i, u i = X (resultantVariableOrder n b (.inl i))) :
    polynomialPrefixBits (radixWordPolynomial base
      ((resultantLinear u).coeff (exponentAtAddress spatialBase s.val)))
        (polynomialPrefixAddress parameter bit) =
      resultantLinearLiteral n spatialBase base s.val parameter.val bit.val := by
  rw [polynomialPrefixBits_at, radixLinearCoeff hS base s parameter.val u hu]
  unfold resultantLinearLiteral
  split_ifs with h
  · rw [modularBit_one]
    simp only [h, and_true]
  · simp only [h, and_false, decide_false, modularBit, ZMod.val_zero, Nat.zero_testBit]

/-- The last row of the coefficient bank is obtained directly from exponent addresses. -/
def resultantLinearBankGate (q n spatialBase base wire : ℕ) : AddressedGate :=
  let W := 2 ^ q * 2 ^ q
  let localWire := wire % W
  .constant (resultantLinearLiteral n spatialBase base (wire / W) (localWire / 2 ^ q)
    (localWire % 2 ^ q))

/-- Compute the constant gate for a packed coefficient bit of the resultant's linear form. -/
theorem resultantLinearBankGate_directory {q n spatialBase base wire : List Bool → ℕ}
    (hq : UnaryFn q) (hn : UnaryFn n) (hs : DirectoryNat spatialBase) (hb : DirectoryNat base)
    (hi : DirectoryNat wire) :
    DirectoryGate (fun x => resultantLinearBankGate (q x) (n x) (spatialBase x) (base x)
      (wire x)) := by
  let N := DirectoryNat.twoPow hq
  let W := N.mul N
  let block := hi.mod W
  exact resultantLinearLiteral_directory hn hs hb (hi.div W) (block.div N) (block.mod N)

/-- The sparse literal agrees with the corresponding packed coefficient bit in the linear form after
the equation rows. -/
theorem resultantLinearLiteral_eval {q n b spatialBase : ℕ} (hS : 1 < spatialBase)
    (base : ℕ)
    (f : Fin n → MvPolynomial (Fin n) (MvPolynomial (Fin (n + 1 + (b + 2))) ℤ))
    (u : Option (Fin n) → MvPolynomial (Fin (n + 1 + (b + 2))) ℤ)
    (hu : ∀ i, u i = X (resultantVariableOrder n b (.inl i)))
    (spatial : Fin (spatialBase ^ n)) (parameter bit : Fin (2 ^ q)) :
    resultantLinearLiteral n spatialBase base spatial.val parameter.val bit.val =
      resultantCoefficientBits (q := q) spatialBase base f u
        ((n * spatialBase ^ n + spatial.val) * (2 ^ q * 2 ^ q) +
          (polynomialPrefixAddress parameter bit).val) := by
  symm
  rw [resultantCoefficientBits_at spatialBase base (Nat.pow_pos (by omega)) f u n
    spatial.val spatial.isLt (polynomialPrefixAddress parameter bit), dite_eq_right (lt_irrefl n)]
  exact resultantLinearLiteral_prefix hS base spatial parameter bit u hu

/-- The last-row gate agrees with the full affine resultant coefficient bank. -/
theorem resultantLinearBankGate_eval {q n b spatialBase : ℕ} (hS : 1 < spatialBase)
    (base : ℕ)
    (f : Fin n → MvPolynomial (Fin n) (MvPolynomial (Fin (n + 1 + (b + 2))) ℤ))
    (u : Option (Fin n) → MvPolynomial (Fin (n + 1 + (b + 2))) ℤ)
    (hu : ∀ i, u i = X (resultantVariableOrder n b (.inl i)))
    (wire : Fin (spatialBase ^ n * (2 ^ q * 2 ^ q))) (read : ℕ → Bool) :
    (resultantLinearBankGate q n spatialBase base wire.val).eval read =
      resultantCoefficientBits (q := q) spatialBase base f u
        (n * spatialBase ^ n * (2 ^ q * 2 ^ q) + wire.val) := by
  obtain ⟨s, w, hw⟩ := exists_block_address wire
  obtain ⟨p, i, hp⟩ := exists_block_address w
  have hS' : wire.val / (2 ^ q * 2 ^ q) = s.val := by
    rw [hw, block_address_div s w]
  have hW : wire.val % (2 ^ q * 2 ^ q) = w.val := by
    rw [hw, block_address_mod s w]
  have hP : w.val / 2 ^ q = p.val := by rw [hp, block_address_div p i]
  have hI : w.val % 2 ^ q = i.val := by rw [hp, block_address_mod p i]
  have hAddr : n * spatialBase ^ n * (2 ^ q * 2 ^ q) + wire.val =
      (n * spatialBase ^ n + s.val) * (2 ^ q * 2 ^ q) + (polynomialPrefixAddress p i).val := by
    rw [hw, show w = polynomialPrefixAddress p i from Fin.ext hp, Nat.add_mul, Nat.add_assoc]
  rw [resultantLinearBankGate, AddressedGate.eval, hS', hW, hP, hI, hAddr]
  exact resultantLinearLiteral_eval hS base f u hu s p i

end RelativizedClasses
