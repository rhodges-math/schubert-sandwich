import Mathlib.Algebra.MvPolynomial.Eval
import SchubertSandwich.RealAlgebraicSets.Roadmaps.StandardPartHom

/-! # Specialization of polynomial constraints at a standard part

The reduction map preserves polynomial evaluation. In particular,
equalities and weak inequalities survive the specialization, with the
deformation parameter sent to zero.
-/

namespace RealAlgebraicSets

open MvPolynomial

variable {K σ : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]

/-- Taking standard parts commutes with evaluation over the old field. -/
theorem infinitesimalStandardPart_eval₂ (hK : HasQuadraticFactors K)
    (p : MvPolynomial σ K) (x : σ → boundedInfinitesimalSubring K) :
    infinitesimalStandardPart hK (eval₂ (boundedInfinitesimalConstant K) x p) =
      eval (fun i => infinitesimalStandardPart hK (x i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [eval₂_C, eval_C, infinitesimalStandardPart_constant]
  | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
  | mul_X p i hp => simp only [eval₂_mul, eval₂_X, map_mul, eval_X, hp]

end RealAlgebraicSets
