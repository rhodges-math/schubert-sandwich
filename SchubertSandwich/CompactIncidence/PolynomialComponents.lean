import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Analysis.Complex.Basic

/-! # Real components of complex-coefficient polynomials

Taking real coefficient parts preserves real-coordinate evaluation and cannot increase
total degree. This records rational matrix expressions in real target coordinates.
-/

namespace CompactIncidence

open MvPolynomial
open scoped Classical

variable {σ : Type*}

/-- Take the real part of each complex polynomial coefficient. -/
noncomputable def realPartPolynomial (p : MvPolynomial σ ℂ) : MvPolynomial σ ℝ :=
  AddMonoidAlgebra.map Complex.reAddGroupHom p

/-- Each coefficient of the real-part polynomial is the real coefficient part. -/
@[simp] theorem coeff_realPartPolynomial (p : MvPolynomial σ ℂ) (m : σ →₀ ℕ) :
    (realPartPolynomial p).coeff m = (p.coeff m).re := rfl

/-- Taking real coefficient parts can only remove monomials from support. -/
theorem support_realPartPolynomial (p : MvPolynomial σ ℂ) :
    (realPartPolynomial p).support ⊆ p.support := by
  intro m hm
  simp only [mem_support_iff, coeff_realPartPolynomial] at hm ⊢
  intro hzero
  exact hm (by rw [hzero, Complex.zero_re])

/-- Taking coefficientwise real parts cannot increase total degree. -/
theorem totalDegree_realPartPolynomial (p : MvPolynomial σ ℂ) :
    (realPartPolynomial p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_realPartPolynomial p)

/-- On real coordinates, taking coefficient parts commutes with evaluated real parts. -/
theorem aeval_realPartPolynomial (p : MvPolynomial σ ℂ) (x : σ → ℝ) :
    aeval x (realPartPolynomial p) = (aeval (fun i => (x i : ℂ)) p).re := by
  change eval₂ (RingHom.id ℝ) x (realPartPolynomial p) =
    (eval₂ (RingHom.id ℂ) (fun i => (x i : ℂ)) p).re
  unfold eval₂ realPartPolynomial
  simp only [AddMonoidAlgebra.coeff_map]
  rw [Finsupp.sum_mapRange_index (fun _ => by simp)]
  change _ = Complex.reAddGroupHom _
  rw [map_finsuppSum]
  congr 1
  funext m c
  have hpowers : m.prod (fun i k => (x i : ℂ) ^ k) =
      ((m.prod (fun i k => x i ^ k) : ℝ) : ℂ) := by
    simp [Finsupp.prod]
  change c.re * m.prod (fun i k => x i ^ k) =
    (c * m.prod (fun i k => (x i : ℂ) ^ k)).re
  rw [hpowers]
  simp only [Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]

end CompactIncidence
