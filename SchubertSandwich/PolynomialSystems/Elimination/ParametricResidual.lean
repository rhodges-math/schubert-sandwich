import SchubertSandwich.PolynomialSystems.Elimination.ParametricDerivatives

/-! # Invertibility of the derivative at a simple parametric root -/

namespace PolynomialSystems

open MvPolynomial

variable {σ : Type*} [Fintype σ]

private theorem residual_derivative_first {F : σ → MvPolynomial σ (Polynomial ℂ)}
    {z : ℂ × (σ → ℂ)} {A : (ℂ × (σ → ℂ)) →L[ℂ] (ℂ × (σ → ℂ))}
    (hA : HasFDerivAt (parameterResidual F) A z) (u : ℂ × (σ → ℂ)) :
    (A u).1 = u.1 := by
  let L := ContinuousLinearMap.fst ℂ ℂ (σ → ℂ)
  have hcomp := L.hasFDerivAt.comp z hA
  have h : HasFDerivAt (Prod.fst : ℂ × (σ → ℂ) → ℂ) (L.comp A) z := hcomp
  have he := h.unique (hasFDerivAt_fst (𝕜 := ℂ) (p := z))
  exact congrArg (fun B : (ℂ × (σ → ℂ)) →L[ℂ] ℂ => B u) he

private theorem residual_derivative_variables {F : σ → MvPolynomial σ (Polynomial ℂ)}
    {z : ℂ × (σ → ℂ)} {A : (ℂ × (σ → ℂ)) →L[ℂ] (ℂ × (σ → ℂ))}
    (hA : HasFDerivAt (parameterResidual F) A z)
    (hx : IsSimpleRoot (fun i => specializePolynomial z.1 (F i)) z.2) (u : σ → ℂ) :
    (A (0, u)).2 = hx.derivativeEquiv u := by
  let I : (σ → ℂ) →L[ℂ] (ℂ × (σ → ℂ)) :=
    (0 : (σ → ℂ) →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ (σ → ℂ))
  let L := ContinuousLinearMap.snd ℂ ℂ (σ → ℂ)
  have hin : HasFDerivAt (fun x : σ → ℂ => (z.1, x)) I z.2 :=
    (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
  have hcomp := L.hasFDerivAt.comp z hA
  have hsub := hcomp.comp z.2 hin
  have hp : HasFDerivAt (systemEval (fun i => specializePolynomial z.1 (F i)))
      ((L.comp A).comp I) z.2 := hsub
  have he := hp.unique (system_hasStrictFDerivAt _ z.2).hasFDerivAt
  have heval := congrArg (fun B : (σ → ℂ) →L[ℂ] (σ → ℂ) => B u) he
  change (A (0, u)).2 = (Matrix.mulVecLin
    (systemJacobian (fun i => specializePolynomial z.1 (F i)) z.2)).toContinuousLinearMap u at heval
  rw [← hx.derivativeEquiv_coe] at heval
  exact heval

/-- At a simple parametric root the parameter-residual map has a strict derivative
that is a continuous linear equivalence. -/
theorem parameterResidual_hasStrictEquiv (F : σ → MvPolynomial σ (Polynomial ℂ))
    (z : ℂ × (σ → ℂ)) (hx : IsSimpleRoot (fun i => specializePolynomial z.1 (F i)) z.2) :
    ∃ E : (ℂ × (σ → ℂ)) ≃L[ℂ] (ℂ × (σ → ℂ)),
      HasStrictFDerivAt (parameterResidual F) E.toContinuousLinearMap z := by
  obtain ⟨A, hA⟩ := parameterResidual_hasStrictFDerivAt F z
  let b := (A (1, 0)).2
  let E := parameterResidualEquiv hx.derivativeEquiv b
  have hEq : A = E.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro u
    apply Prod.ext
    · exact residual_derivative_first hA.hasFDerivAt u
    · change (A u).2 = hx.derivativeEquiv u.2 + u.1 • b
      have hdecomp : u = u.1 • ((1 : ℂ), (0 : σ → ℂ)) + (0, u.2) := by
        apply Prod.ext <;> simp
      have hu : A u = u.1 • A (1, 0) + A (0, u.2) := by
        conv_lhs => rw [hdecomp]
        rw [map_add, map_smul]
      rw [hu]
      change u.1 • b + (A (0, u.2)).2 = hx.derivativeEquiv u.2 + u.1 • b
      rw [residual_derivative_variables hA.hasFDerivAt hx, add_comm]
  exact ⟨E, hEq ▸ hA⟩

end PolynomialSystems
