import SchubertSandwich.PolynomialSystems.Elimination.ProjectiveCertificate
import SchubertSandwich.PolynomialSystems.Elimination.Homogenization
import SchubertSandwich.PolynomialSystems.SimpleRoots
import Mathlib.Algebra.MvPolynomial.Equiv

/-! # Polynomial dependence on a coefficient parameter -/

namespace PolynomialSystems

open MvPolynomial

variable {σ K : Type*} [Field K]

/-- Interpret the coefficient parameter as the new variable of the polynomial. -/
noncomputable def parameterPolynomial (p : MvPolynomial σ (Polynomial K)) :
    MvPolynomial (Option σ) K := (optionEquivRight K σ).symm p

/-- Evaluation in the new variable is exactly coefficient specialization. -/
theorem aeval_parameterPolynomial (p : MvPolynomial σ (Polynomial K)) (t : K) (x : σ → K) :
    aeval (projectiveLift t x) (parameterPolynomial p) = aeval x (specializePolynomial t p) := by
  let E := optionEquivRight K σ
  let source : MvPolynomial (Option σ) K →+* K := (aeval (projectiveLift t x)).toRingHom
  let target : MvPolynomial (Option σ) K →+* K :=
    (aeval x).toRingHom.comp ((map (Polynomial.evalRingHom t)).comp E.toRingHom)
  have h : source = target := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [source, target, E]
    · intro i
      cases i with
      | none => simp [source, target, E]
      | some i => simp [source, target, E]
  have he := DFunLike.congr_fun h (E.symm p)
  change aeval (projectiveLift t x) (E.symm p) =
    aeval x (specializePolynomial t (E (E.symm p))) at he
  rw [E.apply_symm_apply] at he
  exact he

variable [Fintype σ]

/-- Evaluating a polynomial jointly in a complex parameter and in its variables is continuous. -/
theorem continuous_specialized_aeval (p : MvPolynomial σ (Polynomial ℂ)) :
    Continuous (fun z : ℂ × (σ → ℂ) => aeval z.2 (specializePolynomial z.1 p)) := by
  have hlift : Continuous (fun z : ℂ × (σ → ℂ) => projectiveLift z.1 z.2) := by
    apply continuous_pi
    intro i
    cases i with
    | none => exact continuous_fst
    | some i => exact (continuous_apply i).comp continuous_snd
  have hpoly : Continuous (fun y : Option σ → ℂ => aeval y (parameterPolynomial p)) :=
    continuous_iff_continuousAt.mpr fun y => (aeval_hasStrictFDerivAt _ y).continuousAt
  simpa only [Function.comp_def, aeval_parameterPolynomial] using hpoly.comp hlift

end PolynomialSystems
