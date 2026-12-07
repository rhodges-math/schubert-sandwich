import SchubertSandwich.AlgebraicAlgorithms.Algebra.Routing.ProjectionWordAddresses

/-! # Read one active moment-projection term from the exact resultant -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))
private abbrev RawResultant (n b : ℕ) :=
  MvPolynomial (Option (Fin (n + 1))) (Polynomial (Polynomial (MvPolynomial (Fin b) ℤ)))

/-- Each active projected term reads the selected deformation/moment coefficient
and multiplies it by the corresponding power. -/
theorem momentProjectionFactor_term {q n b base j outer inner lift : ℕ} (hb : 1 < base)
    (hj : j < base) (ho : outer < base) (hi : inner < base) (hl : lift < base)
    (hN : base ^ (n + 2 + (b + 2)) ≤ 2 ^ q)
    (P : RawResultant n b) (hp : (flattenResultant (n + 1) b P).totalDegree < base)
    (direction : ℕ) (u : Fin b →₀ ℕ) (hu : ∀ i, u i < base)
    (t : Fin (base ^ (n + 1))) (hPower : momentProjectionExponent n base t.val < 2 ^ q) :
    let f := momentProjectionFactor n base outer inner lift (direction : Word q)
      (radixWordPolynomial base (flattenResultant (n + 1) b P))
      (radixExponent base (u.cons j)) t.val
    let e := ((linearExponentAddresses hb).symm t).val
    f 0 * f 1 = (momentProjectionTerm
      (dropLiftCoefficient (nestedCoefficient P outer inner) lift) direction j u e : Word q) := by
  intro f e
  let E := resultantFlatExponent (insertLiftExponent lift e) outer inner u
  let a := projectedResultantCoefficientAddress n base outer inner lift
    (radixExponent base (u.cons j)) t.val
  have he : ∀ i, e i < base := ((linearExponentAddresses hb).symm t).property
  have hE : ∀ i, E i < base := resultantFlatExponent_digits
    (insertLiftExponent_digits hl he) ho hi hu
  have hAddress : a = radixExponent base E := by
    unfold a
    rw [← linearRadixWeight_symm hb t]
    exact projectedResultantCoefficientAddress_eq (by omega) hj outer inner lift e (he none) u
  have ha : a < 2 ^ q := by
    rw [hAddress]
    exact (radixExponent_lt hb E hE).trans_le hN
  have ht : e none = t.val % base := linearExponentAddresses_head hb t
  have hD : radixExponent base (u.cons j) % base = j := radixExponent_cons_mod hj u
  have hPow : (∑ i : Fin n, i.val * e (some i)) = momentProjectionExponent n base t.val :=
    momentProjectionExponent_eq hb t
  by_cases h : e none = j
  · have hGuard : t.val < base ^ (n + 1) ∧ t.val % base = radixExponent base (u.cons j) % base ∧
        a < 2 ^ q := ⟨t.isLt, ht.symm.trans (h.trans hD.symm), ha⟩
    have hf0 : f 0 = ((((dropLiftCoefficient (nestedCoefficient P outer inner) lift).coeff
      e).coeff u :
        ℤ) : Word q) := by
      dsimp only [f, momentProjectionFactor]
      rw [ite_eq_left rfl, ite_eq_left hGuard]
      change (radixWordPolynomial base (flattenResultant (n + 1) b P)).coeff a = _
      have hRead : (radixPolynomial base (flattenResultant (n + 1) b P)).coeff a =
          ((dropLiftCoefficient (nestedCoefficient P outer inner) lift).coeff e).coeff u := by
        rw [hAddress, coeff_radixPolynomial base hb _ hp E hE]
        exact flattenResultant_projectedCoeff P outer inner lift e u
      rw [radixWordPolynomial, Polynomial.coeff_map]
      exact congrArg (Int.castRingHom (Word q)) hRead
    have hf1 : f 1 = (direction : Word q) ^ momentProjectionExponent n base t.val := by
      dsimp only [f, momentProjectionFactor]
      rw [ite_eq_right (by decide : (1 : ℕ) ≠ 0), ite_eq_left rfl, ite_eq_left hPower]
    rw [hf0, hf1, momentProjectionTerm, ite_eq_left h, hPow, Int.cast_mul, Int.cast_pow,
      Int.cast_natCast]
  · have hNo : ¬(t.val < base ^ (n + 1) ∧ t.val % base = radixExponent base (u.cons j) % base ∧
        a < 2 ^ q) := fun ht' => h (ht.trans (ht'.2.1.trans hD))
    have hf0 : f 0 = 0 := by
      dsimp only [f, momentProjectionFactor]
      rw [ite_eq_left rfl, ite_eq_right hNo]
    rw [hf0, zero_mul, momentProjectionTerm, ite_eq_right h, Int.cast_zero]

end RelativizedClasses
