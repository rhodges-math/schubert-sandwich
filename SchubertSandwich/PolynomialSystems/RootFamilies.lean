import SchubertSandwich.PolynomialSystems.SimpleRoots
import SchubertSandwich.PolynomialSystems.Perturbation
import SchubertSandwich.PolynomialSystems.Persistence
import Mathlib.Topology.Separation.Hausdorff

/-! # Persistence of finite families of simple polynomial zeros

The parameter-residual map has a triangular derivative with the nonsingular Jacobian
as its lower diagonal block. Inversion gives a nearby zero in each prescribed neighborhood.
-/

namespace PolynomialSystems

open MvPolynomial Filter
open scoped Classical Topology

variable {σ : Type*} [Fintype σ]

/-- The invertible triangular linear map for a parameter and a residual derivative. -/
noncomputable def parameterResidualEquiv (J : (σ → ℂ) ≃L[ℂ] (σ → ℂ)) (b : σ → ℂ) :
    (ℂ × (σ → ℂ)) ≃L[ℂ] (ℂ × (σ → ℂ)) :=
  ({ toFun := fun p => (p.1, J p.2 + p.1 • b)
     invFun := fun q => (q.1, J.symm (q.2 - q.1 • b))
     left_inv := by intro p; simp
     right_inv := by intro q; simp
     map_add' := by
       intro p q
       apply Prod.ext
       · rfl
       · simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]
         abel
     map_smul' := by
       intro c p
       apply Prod.ext
       · rfl
       · change J (c • p.2) + (c * p.1) • b = c • (J p.2 + p.1 • b)
         simp only [map_smul, smul_add, smul_smul] } :
    (ℂ × (σ → ℂ)) ≃ₗ[ℂ] (ℂ × (σ → ℂ))).toContinuousLinearEquiv

omit [Fintype σ] in
/-- Evaluating the prescribed perturbation adds the matching coordinate pure powers. -/
theorem systemEval_diagonalPerturbation (f : σ → MvPolynomial σ ℂ) (D : σ → ℕ)
    (ε : ℂ) (x : σ → ℂ) :
    systemEval (diagonalPerturbation f D ε) x =
      systemEval f x + ε • (fun i => x i ^ (D i)) := by
  funext i
  simp [systemEval, diagonalPerturbation]

/-- A simple root gives an invertible strict derivative of the parameter-residual map. -/
theorem IsSimpleRoot.parameter_hasStrictFDerivAt {f : σ → MvPolynomial σ ℂ} {x : σ → ℂ}
    (hx : IsSimpleRoot f x) (D : σ → ℕ) :
    HasStrictFDerivAt
      (fun p : ℂ × (σ → ℂ) => (p.1, systemEval (diagonalPerturbation f D p.1) p.2))
      (parameterResidualEquiv hx.derivativeEquiv (fun i => x i ^ (D i))).toContinuousLinearMap
      (0, x) := by
  let pure : σ → MvPolynomial σ ℂ := fun i => X i ^ (D i)
  have hsnd : HasStrictFDerivAt (Prod.snd : ℂ × (σ → ℂ) → (σ → ℂ))
      (ContinuousLinearMap.snd ℂ ℂ (σ → ℂ)) ((0 : ℂ), x) := hasStrictFDerivAt_snd
  have hsystem := (system_hasStrictFDerivAt f x).comp ((0 : ℂ), x) hsnd
  have hpure := (system_hasStrictFDerivAt pure x).comp ((0 : ℂ), x) hsnd
  have hfst : HasStrictFDerivAt (Prod.fst : ℂ × (σ → ℂ) → ℂ)
      (ContinuousLinearMap.fst ℂ ℂ (σ → ℂ)) ((0 : ℂ), x) := hasStrictFDerivAt_fst
  have hscaled := hfst.fun_smul hpure
  have hresidual := hsystem.fun_add hscaled
  have hfull := hfst.prodMk hresidual
  have hpureval : systemEval pure x = fun i => x i ^ (D i) := by
    funext i
    simp [systemEval, pure]
  have hfunction : (fun p : ℂ × (σ → ℂ) =>
      (p.1, systemEval f p.2 + p.1 • systemEval pure p.2)) =
        (fun p : ℂ × (σ → ℂ) =>
          (p.1, systemEval (diagonalPerturbation f D p.1) p.2)) := by
    funext p
    rw [systemEval_diagonalPerturbation]
    congr 2
    funext i
    simp [systemEval, pure]
  rw [hfunction] at hfull
  have hderivative : (ContinuousLinearMap.fst ℂ ℂ (σ → ℂ)).prod
      (((Matrix.mulVecLin (systemJacobian f x)).toContinuousLinearMap.comp
        (ContinuousLinearMap.snd ℂ ℂ (σ → ℂ))) +
        (ContinuousLinearMap.fst ℂ ℂ (σ → ℂ)).smulRight (fun i => x i ^ (D i))) =
      (parameterResidualEquiv hx.derivativeEquiv (fun i => x i ^ (D i))).toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro p
    apply Prod.ext
    · rfl
    · change (Matrix.mulVecLin (systemJacobian f x)).toContinuousLinearMap p.2 +
        p.1 • (fun i => x i ^ (D i)) = hx.derivativeEquiv p.2 + p.1 • (fun i => x i ^ (D i))
      rw [← hx.derivativeEquiv_coe]
      rfl
  simpa only [zero_smul, hpureval, zero_add, hderivative] using hfull

/-- Every simple root persists near its original point under all sufficiently small parameters. -/
theorem IsSimpleRoot.eventually_perturbed_zero {f : σ → MvPolynomial σ ℂ} {x : σ → ℂ}
    (hx : IsSimpleRoot f x) (D : σ → ℕ) {U : Set (σ → ℂ)} (hU : U ∈ 𝓝 x) :
    ∀ᶠ ε in 𝓝 (0 : ℂ), ∃ y ∈ U, systemEval (diagonalPerturbation f D ε) y = 0 := by
  exact eventually_exists_zero (hx.parameter_hasStrictFDerivAt D)
    (by simpa only [diagonalPerturbation_zero] using hx.eval_eq_zero) hU

/-- A finite family of distinct simple roots persists as distinct roots at a common parameter. -/
theorem eventually_injective_root_family (f : σ → MvPolynomial σ ℂ) (D : σ → ℕ)
    (s : Finset (σ → ℂ)) (hsimple : ∀ x ∈ s, IsSimpleRoot f x) :
    ∀ᶠ ε in 𝓝 (0 : ℂ), ∃ roots : s → (σ → ℂ), Function.Injective roots ∧
      ∀ a : s, systemEval (diagonalPerturbation f D ε) (roots a) = 0 := by
  obtain ⟨U, hU, hdisjoint⟩ := s.finite_toSet.t2_separation
  have hlocal : ∀ x ∈ s, ∀ᶠ ε in 𝓝 (0 : ℂ),
      ∃ y ∈ U x, systemEval (diagonalPerturbation f D ε) y = 0 := by
    intro x hx
    exact (hsimple x hx).eventually_perturbed_zero D ((hU x).2.mem_nhds (hU x).1)
  have hcommon : ∀ᶠ ε in 𝓝 (0 : ℂ), ∀ x ∈ s,
      ∃ y ∈ U x, systemEval (diagonalPerturbation f D ε) y = 0 :=
    (Filter.eventually_all_finset s).mpr hlocal
  filter_upwards [hcommon] with ε hε
  choose roots hroots using fun a : s => hε a.val a.property
  refine ⟨roots, ?_, fun a => (hroots a).2⟩
  intro a b hab
  apply Subtype.ext
  by_contra hne
  have hdis : Disjoint (U a.val) (U b.val) := hdisjoint a.property b.property hne
  exact Set.disjoint_left.mp hdis (hroots a).1 (hab.symm ▸ (hroots b).1)


end PolynomialSystems
