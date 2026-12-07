import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.ProjectionCoordinateWorker
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.ProjectionInputs

/-! # Exact word readouts of each projected chart coordinate -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))
private abbrev RawResultant (n b : ℕ) :=
  MvPolynomial (Option (Fin (n + 1))) (Polynomial (Polynomial (MvPolynomial (Fin b) ℤ)))

private theorem projectionCoordinateShift_of_none (n base : ℕ) :
    projectionCoordinateShift n base (liftCoordinateEquiv n none).val = 0 := by
  change (if 0 % (n + 1) = 0 then 0 else base ^ (0 % (n + 1) + 1)) = 0
  simp only [Nat.zero_mod, ite_true]

private theorem projectionCoordinateShift_of_some {n : ℕ} (base b : ℕ) (j : Fin n) :
    projectionCoordinateShift n base (liftCoordinateEquiv n (some j)).val =
      base ^ (flatRetainedResultantCoordinate b (some j)).val := by
  have hj : j.val + 1 < n + 1 := Nat.succ_lt_succ j.isLt
  change (if (j.val + 1) % (n + 1) = 0 then 0 else base ^ ((j.val + 1) % (n + 1) + 1)) = _
  rw [Nat.mod_eq_of_lt hj, ite_eq_right (Nat.succ_ne_zero _), flatRetainedResultantCoordinate_val]

private theorem projectionCoordinateDerivative_read {q n b base : ℕ} (hb : 1 < base)
    (hN : base ^ (n + 2 + (b + 2)) ≤ 2 ^ q) (P : RawResultant n b)
    (hP : (flattenResultant (n + 1) b P).totalDegree < base) (slot : Option (Fin n))
    (e : Fin (n + 2 + (b + 2)) →₀ ℕ) (he : ∀ i, e i < base) (bit : Fin (2 ^ q)) :
    let count := base ^ (n + 2 + (b + 2))
    let D := radixDerivativeSchedule q count base (projectionCoordinateShift n base
      (liftCoordinateEquiv n slot).val)
    D.contents (polynomialPrefixBits (radixWordPolynomial base (flattenResultant (n + 1) b
      P))) D.depth
      (radixExponent base e * 2 ^ q + bit.val) =
      modularBit ((flattenResultant (n + 1) b (resultantProjectionOperand P slot)).coeff e
        : Word q) bit := by
  let p := flattenResultant (n + 1) b P
  let j := (⟨radixExponent base e, radixExponent_lt hb e he⟩ : Fin (base ^ (n + 2 + (b + 2))))
  cases slot with
  | none =>
    dsimp only
    rw [projectionCoordinateShift_of_none]
    refine (radixDerivativeSchedule_identity hb hN p hP j bit).trans ?_
    change modularBit ((radixWordPolynomial base p).coeff (radixExponent base e)) bit =
      modularBit (p.coeff e : Word q) bit
    rw [radixWordPolynomial, Polynomial.coeff_map, coeff_radixPolynomial base hb p hP e he]
    rfl
  | some s =>
    let i := flatRetainedResultantCoordinate b (some s)
    dsimp only
    rw [projectionCoordinateShift_of_some base b s]
    let D := radixDerivativeSchedule q (base ^ (n + 2 + (b + 2))) base (base ^ i.val)
    let k := polynomialPrefixAddress (j.castLE hN) bit
    change D.contents (polynomialPrefixBits (radixWordPolynomial base p)) D.depth k.val = _
    rw [← D.eval_eq_contents _ k]
    refine (radixDerivativeSchedule_partial hb hN p hP i j bit).trans ?_
    change modularBit ((radixWordPolynomial base (pderiv i p)).coeff (radixExponent base e)) bit =
      modularBit ((flattenResultant (n + 1) b (pderiv (retainedResultantCoordinate (some s))
        P)).coeff e :
        Word q) bit
    have hd : (pderiv i p).totalDegree < base :=
      (totalDegree_pderiv_le_pred p i le_rfl).trans_lt ((Nat.sub_le _ _).trans_lt hP)
    rw [radixWordPolynomial, Polynomial.coeff_map, coeff_radixPolynomial base hb _ hd e he,
      flattenResultant_retainedPartial]
    rfl

/-- The same arithmetic circuit handles the denominator and all retained numerators. -/
theorem projectionCoordinateWorker_coeff {q n b base outer inner lift : ℕ} (hq : 0 < q)
    (hb : 1 < base) (ho : outer < base) (hi : inner < base) (hl : lift < base)
    (hN : base ^ (n + 2 + (b + 2)) ≤ 2 ^ q) (P : RawResultant n b)
    (hP : (flattenResultant (n + 1) b P).totalDegree < base)
    (hR : (dropLiftCoefficient (nestedCoefficient P outer inner) lift).totalDegree < base)
    (direction : ℕ) (hPower : ∀ t : Fin (base ^ (n + 1)), momentProjectionExponent n base
      t.val < 2 ^ q)
    (slot : Option (Fin n)) (e : Fin (b + 1) →₀ ℕ) (he : ∀ i, e i < base) (bit : Fin (2 ^ q)) :
    let count := base ^ (n + 2 + (b + 2))
    let C := projectionCoordinateWorker q n count base outer inner lift direction
      (liftCoordinateEquiv n slot).val
    let R := dropLiftCoefficient (nestedCoefficient P outer inner) lift
    C.contents (polynomialPrefixBits (radixWordPolynomial base (flattenResultant (n + 1) b
      P))) C.depth
      (radixExponent base e * (wordSumSchedule q).width + bit.val) =
      modularBit ((flattenUnivariate b (projectedChartSource R direction slot)).coeff e : Word
        q) bit := by
  intro count C R
  let D := radixDerivativeSchedule q count base (projectionCoordinateShift n base
    (liftCoordinateEquiv n slot).val)
  have hF := (resultantProjectionInput_degree P slot).trans_lt hP
  have hG := (resultantProjectionInput_readout_degree P outer inner lift slot).trans_lt hR
  have h := momentProjectionFromBank_coeff hq hb ho hi hl hN (resultantProjectionOperand P
    slot) hF hG
    direction (2 ^ q) hPower D (polynomialPrefixBits (radixWordPolynomial base (flattenResultant
      (n + 1) b P)))
    (projectionCoordinateDerivative_read hb hN P hP slot) e he bit
  dsimp only at h
  rw [projectedChartSource_eq_resultant] at h
  exact h

end RelativizedClasses
