import SchubertSandwich.AlgebraicAlgorithms.Algebra.Routing.ProjectionWordAddresses

/-! # Recover the four exponent blocks of a flattened resultant entry -/

namespace PolynomialSystems

variable {n b : ℕ}

/-- Every parameter monomial has a linear-form, outer, inner and base exponent. -/
theorem exists_resultantFlatExponent (e : Fin (n + 1 + (b + 2)) →₀ ℕ) :
    ∃ (t : Option (Fin n) →₀ ℕ) (outer inner : ℕ) (u : Fin b →₀ ℕ),
      resultantFlatExponent t outer inner u = e := by
  let D := Finsupp.equivCongrLeft (M := ℕ) (resultantVariableOrder n b)
  let E : ((Option (Fin n) ⊕ Fin (b + 2)) →₀ ℕ) ≃+
      ((Option (Fin n) →₀ ℕ) × (Fin (b + 2) →₀ ℕ)) := Finsupp.sumFinsuppAddEquivProdFinsupp
  let a := E (D.symm e)
  refine ⟨a.1, a.2 0, a.2.tail 0, a.2.tail.tail, ?_⟩
  change (E.symm (a.1, (a.2.tail.tail.cons (a.2.tail 0)).cons (a.2 0))).mapDomain
    (resultantVariableOrder n b) = e
  rw [Finsupp.cons_tail, Finsupp.cons_tail, Prod.mk.eta, show E.symm a = D.symm e from
    AddEquiv.symm_apply_apply E (D.symm e), ← Finsupp.equivMapDomain_eq_mapDomain,
      ← Finsupp.equivCongrLeft_apply]
  exact D.apply_symm_apply e

/-- An in-range flat monomial has each of its blocks in range. -/
theorem resultantFlatExponent_digits_iff {B outer inner : ℕ} (t : Option (Fin n) →₀ ℕ)
    (u : Fin b →₀ ℕ) : (∀ j, resultantFlatExponent t outer inner u j < B) ↔
      (∀ j, t j < B) ∧ outer < B ∧ inner < B ∧ ∀ j, u j < B := by
  constructor
  · intro h
    let w := (u.cons inner).cons outer
    let E := resultantVariableOrder n b
    have hLeft (i : Option (Fin n)) : resultantFlatExponent t outer inner u (E (.inl i)) = t i := by
      unfold resultantFlatExponent
      rw [Finsupp.mapDomain_apply_of_injective E.injective]
      exact Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inl ..
    have hRight (i : Fin (b + 2)) : resultantFlatExponent t outer inner u (E (.inr i)) = w i := by
      unfold resultantFlatExponent
      rw [Finsupp.mapDomain_apply_of_injective E.injective]
      exact Finsupp.sumFinsuppAddEquivProdFinsupp_symm_inr ..
    refine ⟨fun i => hLeft i ▸ h (E (.inl i)), ?_, ?_, fun i => ?_⟩
    · simpa only [hRight, w, Finsupp.cons_zero] using h (E (.inr 0))
    · simpa only [hRight, w, Finsupp.cons_succ, Finsupp.cons_zero] using h (E (.inr (0 : Fin
      (b + 1)).succ))
    · simpa only [hRight, w, Finsupp.cons_succ] using h (E (.inr i.succ.succ))
  · rintro ⟨ht, ho, hi, hu⟩
    exact resultantFlatExponent_digits ht ho hi hu

end PolynomialSystems
