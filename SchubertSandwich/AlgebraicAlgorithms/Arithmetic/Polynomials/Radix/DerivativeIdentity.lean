import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Radix.DerivativeSchedule

/-! # The unshifted radix derivative circuit copies the coefficient bank -/

namespace RelativizedClasses

open PolynomialSystems Polynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- At stride zero the multiplier is one and the copied coefficient has its original address. -/
theorem radixDerivativeSchedule_identity {q n base : ℕ} (hb : 1 < base) (hC : base ^ n ≤ 2 ^ q)
    (p : MvPolynomial (Fin n) ℤ) (hp : p.totalDegree < base)
    (j : Fin (base ^ n)) (bit : Fin (2 ^ q)) :
    (radixDerivativeSchedule q (base ^ n) base 0).contents
      (polynomialPrefixBits (radixWordPolynomial base p)) (radixDerivativeSchedule q (base ^
        n) base 0).depth
      (j.val * 2 ^ q + bit.val) = modularBit ((radixWordPolynomial (q := q) base p).coeff
        j.val) bit := by
  let S := radixDerivativeSchedule q (base ^ n) base 0
  let k := polynomialPrefixAddress (j.castLE hC) bit
  have hDeg : (radixWordPolynomial (q := q) base p).natDegree < 2 ^ q :=
    Polynomial.natDegree_map_le.trans_lt ((natDegree_radixPolynomial_lt base hb p hp).trans_le hC)
  change S.contents (polynomialPrefixBits (radixWordPolynomial base p)) S.depth k.val = _
  rw [← S.eval_eq_contents _ k, radixDerivativeSchedule_eval _ _ _ _ hDeg]
  simp only [Fin.val_castLE, Nat.div_zero, Nat.zero_mod, Nat.zero_add, j.isLt, hb, and_self,
    ite_true, Nat.add_zero, Nat.cast_one, mul_one]

end RelativizedClasses
