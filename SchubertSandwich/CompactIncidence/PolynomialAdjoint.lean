import SchubertSandwich.CompactIncidence.PolynomialMatrices
import Mathlib.Analysis.Complex.Basic

/-! # Coefficient conjugation and polynomial matrix adjoints

Coefficient conjugation commutes with evaluation at real coordinates, preserves degree,
and realizes the conjugate transpose after matrix evaluation.
-/

namespace CompactIncidence

open MvPolynomial Matrix
open scoped Classical

variable {σ ι κ : Type*}

/-- Conjugate every complex coefficient, leaving all formal source variables unchanged. -/
noncomputable def conjugatePolynomial (p : MvPolynomial σ ℂ) : MvPolynomial σ ℂ :=
  p.map (starRingEnd ℂ)

/-- Coefficient conjugation preserves total degree. -/
theorem conjugatePolynomial_totalDegree (p : MvPolynomial σ ℂ) :
    (conjugatePolynomial p).totalDegree = p.totalDegree := by
  unfold conjugatePolynomial totalDegree
  rw [support_map_of_injective p (show Function.Injective (starRingEnd ℂ) from star_injective)]

/-- Conjugation of coefficients agrees with conjugation at real source coordinates. -/
theorem aeval_conjugatePolynomial (p : MvPolynomial σ ℂ) (x : σ → ℝ) :
    aeval (fun i => (x i : ℂ)) (conjugatePolynomial p) =
      star (aeval (fun i => (x i : ℂ)) p) := by
  change eval (fun i => (x i : ℂ)) (p.map (starRingEnd ℂ)) =
    (starRingEnd ℂ) (eval (fun i => (x i : ℂ)) p)
  rw [eval_map]
  have hcoords : (starRingEnd ℂ) ∘ (fun i => (x i : ℂ)) = fun i => (x i : ℂ) := by
    funext i
    exact Complex.conj_ofReal (x i)
  have hmap := eval₂_comp (starRingEnd ℂ) (fun i => (x i : ℂ)) p
  rw [hcoords] at hmap
  exact hmap.symm

/-- Transpose a polynomial matrix and conjugate its coefficients. -/
noncomputable def polynomialAdjoint (A : Matrix ι κ (MvPolynomial σ ℂ)) :
    Matrix κ ι (MvPolynomial σ ℂ) :=
  A.transpose.map conjugatePolynomial

/-- Polynomial adjoints preserve every uniform entry-degree budget. -/
theorem polynomialAdjoint_totalDegree (A : Matrix ι κ (MvPolynomial σ ℂ)) (d : ℕ)
    (hA : ∀ i j, (A i j).totalDegree ≤ d) (i : κ) (j : ι) :
    (polynomialAdjoint A i j).totalDegree ≤ d := by
  change (conjugatePolynomial (A j i)).totalDegree ≤ d
  rw [conjugatePolynomial_totalDegree]
  exact hA j i

end CompactIncidence
