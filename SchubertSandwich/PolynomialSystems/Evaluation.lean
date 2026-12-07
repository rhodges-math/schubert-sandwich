import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! # Counting zeros by quotient dimension

Evaluation at a common zero factors through the polynomial quotient algebra.
Different zeros yield different algebra homomorphisms, bounding their number by the
dimension of the quotient.
-/

namespace PolynomialSystems

noncomputable section

variable {K σ : Type*} [Field K]

/-- Evaluation at a common zero, as a homomorphism from the polynomial quotient algebra. -/
def rootEvaluation (I : Ideal (MvPolynomial σ K)) (x : MvPolynomial.zeroLocus K I) :
    (MvPolynomial σ K ⧸ I) →ₐ[K] K :=
  Ideal.Quotient.liftₐ I (MvPolynomial.aeval x.1) x.2

/-- Evaluation on a polynomial class agrees with evaluation of the polynomial itself. -/
@[simp] theorem rootEvaluation_mk (I : Ideal (MvPolynomial σ K))
    (x : MvPolynomial.zeroLocus K I) (p : MvPolynomial σ K) :
    rootEvaluation I x (Ideal.Quotient.mk I p) = MvPolynomial.aeval x.1 p :=
  rfl

/-- Distinct common zeros have distinct quotient-algebra evaluation homomorphisms. -/
theorem rootEvaluation_injective (I : Ideal (MvPolynomial σ K)) :
    Function.Injective (rootEvaluation I) := by
  intro x y h
  apply Subtype.ext
  funext i
  have hvariable := congrArg
    (fun φ : (MvPolynomial σ K ⧸ I) →ₐ[K] K => φ (Ideal.Quotient.mk I (MvPolynomial.X i))) h
  simpa only [rootEvaluation_mk, MvPolynomial.aeval_X] using hvariable

/-- A polynomial ideal with a finite-dimensional quotient has finitely many common zeros. -/
theorem finite_zeroLocus (I : Ideal (MvPolynomial σ K))
    [Module.Finite K (MvPolynomial σ K ⧸ I)] : (MvPolynomial.zeroLocus K I).Finite := by
  have : Finite (MvPolynomial.zeroLocus K I) :=
    Finite.of_injective (rootEvaluation I) (rootEvaluation_injective I)
  exact Set.toFinite _

/-- The number of common zeros is bounded by the dimension of the polynomial quotient. -/
theorem card_zeroLocus_le_finrank (I : Ideal (MvPolynomial σ K))
    [Module.Finite K (MvPolynomial σ K ⧸ I)] :
    Nat.card (MvPolynomial.zeroLocus K I) ≤ Module.finrank K (MvPolynomial σ K ⧸ I) :=
  (Nat.card_le_card_of_injective (rootEvaluation I) (rootEvaluation_injective I)).trans
    (card_algHom_le_finrank K (MvPolynomial σ K ⧸ I) K)

end

end PolynomialSystems
