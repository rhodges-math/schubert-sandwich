import SchubertSandwich.AlgebraicAlgorithms.Sampling.Moments.MomentProjectionActiveTerm

/-! # The exact projection of the flattened affine resultant -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))
private abbrev RawResultant (n b : ℕ) :=
  MvPolynomial (Option (Fin (n + 1))) (Polynomial (Polynomial (MvPolynomial (Fin b) ℤ)))

/-- Fixed modular words compute each coefficient of the projected parameter
polynomial, after reading the three selected resultant coefficients. -/
theorem momentProjectionSchedule_coeff {q n b base j outer inner lift : ℕ} (hq : 0 < q)
    (hb : 1 < base) (hj : j < base) (ho : outer < base) (hi : inner < base) (hl : lift < base)
    (hN : base ^ (n + 2 + (b + 2)) ≤ 2 ^ q)
    (P : RawResultant n b) (hp : (flattenResultant (n + 1) b P).totalDegree < base)
    (hProjected : (dropLiftCoefficient (nestedCoefficient P outer inner) lift).totalDegree < base)
    (direction : ℕ) (u : Fin b →₀ ℕ) (hu : ∀ i, u i < base)
    (hPower : ∀ t : Fin (base ^ (n + 1)), momentProjectionExponent n base t.val < 2 ^ q)
    (bit : Fin (2 ^ q)) :
    let C := momentProjectionSchedule q n base outer inner lift
    let R := dropLiftCoefficient (nestedCoefficient P outer inner) lift
    C.contents (polynomialEvalInputs (direction : Word q)
      (radixWordPolynomial base (flattenResultant (n + 1) b P))) C.depth
      (radixExponent base (u.cons j) * (wordSumSchedule q).width + bit.val) =
        modularBit ((((projectToUnivariate (momentDirection direction) R).coeff j).coeff u : ℤ) :
          Word q) bit := by
  intro C R
  let row : Fin (2 ^ q) := ⟨radixExponent base (u.cons j),
    (radixExponent_lt hb _ (Fin.cases hj hu)).trans_le
      ((Nat.pow_le_pow_right (by omega) (by omega :
        b + 1 ≤ n + 2 + (b + 2))).trans hN)⟩
  rw [show radixExponent base (u.cons j) = row.val from rfl]
  rw [momentProjectionSchedule_modular hq n base outer inner lift _ _ row bit]
  let f := momentProjectionFactor n base outer inner lift (direction : Word q)
    (radixWordPolynomial base (flattenResultant (n + 1) b P)) row.val
  let F := fun t => f t 0 * f t 1
  have hCount : base ^ (n + 1) ≤ 2 ^ q :=
    (Nat.pow_le_pow_right (by omega) (by omega : n + 1 ≤ n + 2 + (b + 2))).trans hN
  have hZero (t : ℕ) (ht : ¬t < base ^ (n + 1)) : F t = 0 := by
    have hF : f t 0 = 0 := by
      dsimp only [f, momentProjectionFactor]
      rw [ite_eq_left rfl, ite_eq_right (fun h => ht h.1)]
    rw [show F t = f t 0 * f t 1 from rfl, hF, zero_mul]
  change modularBit (∑ t : Fin (2 ^ q), F t.val) bit = _
  have hSum : (∑ t : Fin (2 ^ q), F t.val) = ∑ t : Fin (base ^ (n + 1)), F t.val := by
    rw [Fin.sum_univ_eq_sum_range F (2 ^ q), Fin.sum_univ_eq_sum_range F (base ^ (n + 1))]
    symm
    exact Finset.sum_subset (Finset.range_subset_range.mpr hCount)
      (fun t _ ht => hZero t (fun h => ht (Finset.mem_range.mpr h)))
  rw [hSum, momentProjection_coeff_sum hb R hProjected, Int.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  exact momentProjectionFactor_term hb hj ho hi hl hN P hp direction u hu t (hPower t)

end RelativizedClasses
