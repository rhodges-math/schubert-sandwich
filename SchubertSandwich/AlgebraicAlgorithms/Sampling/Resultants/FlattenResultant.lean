import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.FlattenParameterPair
import SchubertSandwich.PolynomialSystems.Elimination.FiniteLiftedSigns

/-! # Flat integer coefficients of a resultant with two deformation parameters -/

namespace PolynomialSystems

open MvPolynomial

variable {R : Type*} [CommRing R]

private theorem sumRingEquiv_symm_monomial {σ τ : Type*} (x : σ →₀ ℕ) (y : τ →₀ ℕ) (r : R) :
    (sumRingEquiv R σ τ).symm (monomial x (monomial y r)) =
      monomial (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (x, y)) r := by
  let e : (σ ⊕ τ →₀ ℕ) ≃+ ((σ →₀ ℕ) × (τ →₀ ℕ)) := Finsupp.sumFinsuppAddEquivProdFinsupp
  let E := AddMonoidAlgebra.mapDomainRingEquiv R e
  change E.symm
    (AddMonoidAlgebra.curryRingEquiv.symm
      (AddMonoidAlgebra.single x (AddMonoidAlgebra.single y r))) =
    AddMonoidAlgebra.single (e.symm (x, y)) r
  rw [AddMonoidAlgebra.curryRingEquiv_symm_single]
  apply E.injective
  rw [RingEquiv.apply_symm_apply]
  change _ = AddMonoidAlgebra.mapDomainRingEquiv R e (AddMonoidAlgebra.single (e.symm (x, y)) r)
  rw [AddMonoidAlgebra.mapDomainRingEquiv_single, AddEquiv.apply_symm_apply]

private theorem coeff_flat_sum {σ τ : Type*} (p : MvPolynomial σ (MvPolynomial τ R))
    (x : σ →₀ ℕ) (y : τ →₀ ℕ) :
    ((sumRingEquiv R σ τ).symm p).coeff (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (x, y)) =
      (p.coeff x).coeff y := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hP hQ => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hP, hQ]
  | monomial t f =>
    induction f using MvPolynomial.induction_on' with
    | add f g hF hG => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hF, hG]
    | monomial u r =>
      rw [sumRingEquiv_symm_monomial, coeff_monomial, coeff_monomial]
      let e : ((σ →₀ ℕ) × (τ →₀ ℕ)) ≃+ (σ ⊕ τ →₀ ℕ) :=
        Finsupp.sumFinsuppAddEquivProdFinsupp.symm
      change (if e (t, u) = e (x, y) then r else 0) = _
      by_cases h : t = x
      · subst t
        simp only [e.injective.eq_iff, Prod.mk.injEq, true_and, ite_true, coeff_monomial]
      · have he : (t, u) ≠ (x, y) := fun he => h (congrArg Prod.fst he)
        have hn := e.injective.ne he
        rw [ite_eq_right hn, ite_eq_right h, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]

/-- Splitting the variable set reads the coefficient at the corresponding pair of exponents. -/
theorem coeff_sumRingEquiv {σ τ : Type*} (p : MvPolynomial (σ ⊕ τ) R)
    (x : σ →₀ ℕ) (y : τ →₀ ℕ) :
    (((sumRingEquiv R σ τ) p).coeff x).coeff y =
      p.coeff (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (x, y)) := by
  rw [← coeff_flat_sum, RingEquiv.symm_apply_apply]

/-- Linear-form variables come first, followed by outer parameter, inner
parameter, and the remaining base coordinates. -/
def resultantVariableOrder (n b : ℕ) :
    (Option (Fin n) ⊕ Fin (b + 2)) ≃ Fin (n + 1 + (b + 2)) :=
  (Equiv.sumCongr (liftCoordinateEquiv n) (Equiv.refl _)).trans finSumFinEquiv

/-- Compose the coefficient-ring isomorphisms for the full resultant. -/
noncomputable def flattenResultant (n b : ℕ) :
    MvPolynomial (Option (Fin n)) (Polynomial (Polynomial (MvPolynomial (Fin b) R))) →+*
      MvPolynomial (Fin (n + 1 + (b + 2))) R :=
  (rename (resultantVariableOrder n b)).toRingHom.comp
    ((sumRingEquiv R (Option (Fin n)) (Fin (b + 2))).symm.toRingHom.comp
      (map (flattenParameterPair b)))

/-- The exponent in the flattened integer array corresponding to a nested
coefficient. -/
noncomputable def resultantFlatExponent {n b : ℕ} (x : Option (Fin n) →₀ ℕ) (outer inner : ℕ)
    (e : Fin b →₀ ℕ) : Fin (n + 1 + (b + 2)) →₀ ℕ :=
  Finsupp.mapDomain (resultantVariableOrder n b)
    (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (x, (e.cons inner).cons outer))

/-- Flattened resultant coefficients recover the spatial monomial and both parameter coefficients at
their combined exponent. -/
theorem flattenResultant_coeff {n b : ℕ}
    (p : MvPolynomial (Option (Fin n)) (Polynomial (Polynomial (MvPolynomial (Fin b) R))))
    (x : Option (Fin n) →₀ ℕ) (outer inner : ℕ) (e : Fin b →₀ ℕ) :
    (flattenResultant n b p).coeff (resultantFlatExponent x outer inner e) =
      ((nestedCoefficient p outer inner).coeff x).coeff e := by
  change (rename (resultantVariableOrder n b)
    ((sumRingEquiv R (Option (Fin n)) (Fin (b + 2))).symm (map (flattenParameterPair b) p))).coeff
      (Finsupp.mapDomain (resultantVariableOrder n b)
        (Finsupp.sumFinsuppAddEquivProdFinsupp.symm (x, (e.cons inner).cons outer))) = _
  rw [coeff_rename_mapDomain _ (resultantVariableOrder n b).injective, coeff_flat_sum]
  exact flattenParameterPair_nestedCoeff p outer inner e x

end PolynomialSystems
