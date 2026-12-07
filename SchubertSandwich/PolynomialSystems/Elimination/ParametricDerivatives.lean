import SchubertSandwich.PolynomialSystems.Elimination.CoefficientParameter
import SchubertSandwich.PolynomialSystems.RootFamilies

/-! # Strict derivatives of polynomial systems with a coefficient parameter -/

namespace PolynomialSystems

open MvPolynomial

variable {σ : Type*} [Fintype σ]

private noncomputable def parameterJoin : (ℂ × (σ → ℂ)) →L[ℂ] (Option σ → ℂ) :=
  ContinuousLinearMap.pi fun i =>
    i.elim (ContinuousLinearMap.fst ℂ ℂ (σ → ℂ)) fun j =>
      (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℂ ℂ (σ → ℂ))

private noncomputable def parameterSplit : (Option σ → ℂ) →L[ℂ] (ℂ × (σ → ℂ)) :=
  (ContinuousLinearMap.proj none).prod
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (some i))

omit [Fintype σ] in
private theorem parameterJoin_apply (z : ℂ × (σ → ℂ)) :
    parameterJoin z = projectiveLift z.1 z.2 := by
  funext i
  cases i <;> simp [parameterJoin, projectiveLift]

omit [Fintype σ] in
private theorem parameterSplit_apply (z : Option σ → ℂ) :
    parameterSplit z = (z none, fun i => z (some i)) := rfl

/-- Keep the parameter and return the vector of polynomial residuals. -/
noncomputable def parameterResidual (F : σ → MvPolynomial σ (Polynomial ℂ))
    (z : ℂ × (σ → ℂ)) : ℂ × (σ → ℂ) :=
  (z.1, systemEval (fun i => specializePolynomial z.1 (F i)) z.2)

/-- Polynomial residuals with a coefficient parameter admit a strict derivative. -/
theorem parameterResidual_hasStrictFDerivAt (F : σ → MvPolynomial σ (Polynomial ℂ))
    (z : ℂ × (σ → ℂ)) :
    ∃ A : (ℂ × (σ → ℂ)) →L[ℂ] (ℂ × (σ → ℂ)), HasStrictFDerivAt (parameterResidual F) A z := by
  let P : Option σ → MvPolynomial (Option σ) ℂ := fun i =>
    i.elim (X none) (fun j => parameterPolynomial (F j))
  have hmap : parameterResidual F = parameterSplit ∘ systemEval P ∘ parameterJoin := by
    funext z'
    rw [Function.comp_apply, Function.comp_apply, parameterSplit_apply, parameterJoin_apply]
    apply Prod.ext
    · simp [parameterResidual, systemEval, P]
    · funext i
      simp [parameterResidual, systemEval, P, aeval_parameterPolynomial]
  rw [hmap]
  have h := system_hasStrictFDerivAt P (parameterJoin z)
  have hm := h.comp z parameterJoin.hasStrictFDerivAt
  have hs : HasStrictFDerivAt parameterSplit parameterSplit (systemEval P (parameterJoin z)) :=
    parameterSplit.hasStrictFDerivAt
  have hdone := hs.comp z hm
  exact ⟨_, hdone⟩

end PolynomialSystems
