
import SchubertSandwich.AlgebraicAlgorithms.Neff.Roots.SturmCount
import SchubertSandwich.AlgebraicAlgorithms.Neff.Contours.ContourSegments
import Mathlib.Algebra.Polynomial.FieldDivision

/-! # Signed remainder counts of zeros on a line segment -/

namespace PolynomialSystems

open Polynomial Finset
open scoped Polynomial

/-- Select a real component of each coefficient of a complex polynomial. -/
noncomputable def componentPolynomial (q : ℂ[X]) (imag : Bool) : ℝ[X] :=
  ∑ j ∈ range (q.natDegree + 1),
    monomial j (if imag then (q.coeff j).im else (q.coeff j).re)

/-- Selecting the real or imaginary component acts coefficientwise on a complex polynomial. -/
@[simp] theorem componentPolynomial_coeff (q : ℂ[X]) (imag : Bool) (j : ℕ) :
    (componentPolynomial q imag).coeff j = if imag then (q.coeff j).im else (q.coeff j).re := by
  classical
  by_cases hj : j ≤ q.natDegree
  · rw [componentPolynomial, finsetSum_coeff, Finset.sum_eq_single j]
    · simp
    · intro i _ hne
      exact coeff_monomial_of_ne _ hne.symm
    · simp [Finset.mem_range, Nat.lt_succ_of_le hj]
  · rw [componentPolynomial, finsetSum_coeff, coeff_eq_zero_of_natDegree_lt (by omega : _ < j)]
    cases imag <;> simp only [Bool.false_eq_true, ↓reduceIte,
      Complex.zero_re, Complex.zero_im]
    all_goals
      apply Finset.sum_eq_zero
      intro i hi
      exact coeff_monomial_of_ne _ (by have hib := Finset.mem_range.mp hi; omega)

/-- The complex polynomial recombines its two component polynomials coefficient by coefficient. -/
theorem componentPolynomial_recombine (q : ℂ[X]) :
    (componentPolynomial q false).map Complex.ofRealHom +
      C Complex.I * (componentPolynomial q true).map Complex.ofRealHom = q := by
  ext j
  simp only [coeff_add, coeff_C_mul, coeff_map, componentPolynomial_coeff,
    Bool.false_eq_true, ↓reduceIte]
  change (↑(q.coeff j).re : ℂ) + Complex.I * ↑(q.coeff j).im = q.coeff j
  rw [mul_comm Complex.I, Complex.re_add_im]

/-- On the real axis, evaluating a component polynomial selects the corresponding component of the
complex value. -/
theorem componentPolynomial_eval (q : ℂ[X]) (t : ℝ) (imag : Bool) :
    (componentPolynomial q imag).eval t =
      if imag then (q.eval (t : ℂ)).im else (q.eval (t : ℂ)).re := by
  simp only [componentPolynomial, eval_finsetSum, eval_monomial]
  rw [eval_eq_sum_range]
  cases imag <;> simp [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    ← Complex.ofReal_pow]

/-- Pull back a complex polynomial along the affine map of the unit interval to the line segment. -/
noncomputable def linePolynomial (q : ℂ[X]) (a b : ℂ) : ℂ[X] :=
  q.comp (C a + C (b - a) * X)

/-- The affine substitution evaluates the original polynomial at the corresponding point of the
contour edge. -/
@[simp] theorem linePolynomial_eval (q : ℂ[X]) (a b : ℂ) (t : ℝ) :
    (linePolynomial q a b).eval (t : ℂ) = q.eval (contourPoint a b t) := by
  simp [linePolynomial, eval_comp, contourPoint, mul_comm]

private theorem linePolynomial_separable {q : ℂ[X]} (hq : q.Separable) {a b : ℂ}
    (hab : a ≠ b) : (linePolynomial q a b).Separable := by
  let ℓ := C a + C (b - a) * X
  have hℓ : ℓ.derivative = C (b - a) := by simp [ℓ]
  have hcop := (show IsCoprime q q.derivative from hq).map (compRingHom ℓ)
  change IsCoprime (q.comp ℓ) (q.derivative.comp ℓ) at hcop
  have hunit : IsUnit (C (b - a)) := isUnit_C.mpr (Ne.isUnit (sub_ne_zero.mpr hab.symm))
  change IsCoprime (q.comp ℓ) (q.comp ℓ).derivative
  rw [derivative_comp, hℓ, isCoprime_mul_unit_left_right hunit]
  exact hcop

/-- The real and imaginary equations on the segment have a common zero exactly at a root
of the original polynomial on that segment. -/
noncomputable def lineRootPolynomial (q : ℂ[X]) (a b : ℂ) : ℝ[X] :=
  EuclideanDomain.gcd (componentPolynomial (linePolynomial q a b) false)
    (componentPolynomial (linePolynomial q a b) true)

/-- The real parameter polynomial vanishes exactly where the contour edge meets a complex root. -/
theorem lineRootPolynomial_eval_eq_zero_iff (q : ℂ[X]) (a b : ℂ) (t : ℝ) :
    (lineRootPolynomial q a b).eval t = 0 ↔ q.eval (contourPoint a b t) = 0 := by
  change Polynomial.IsRoot (EuclideanDomain.gcd _ _) t ↔ _
  rw [isRoot_gcd_iff_isRoot_left_right]
  simp only [Polynomial.IsRoot, componentPolynomial_eval, Bool.false_eq_true,
    ↓reduceIte, linePolynomial_eval]
  exact ⟨fun h => Complex.ext h.1 h.2, fun h => by simp [h]⟩

/-- A nondegenerate line inherits separability of its common root polynomial. -/
theorem lineRootPolynomial_separable {q : ℂ[X]} (hq : q.Separable) {a b : ℂ}
    (hab : a ≠ b) : (lineRootPolynomial q a b).Separable := by
  let qℓ := linePolynomial q a b
  let g := lineRootPolynomial q a b
  have hre : g ∣ componentPolynomial qℓ false := EuclideanDomain.gcd_dvd_left _ _
  have him : g ∣ componentPolynomial qℓ true := EuclideanDomain.gcd_dvd_right _ _
  have hdvd : g.map Complex.ofRealHom ∣ qℓ := by
    rw [← componentPolynomial_recombine qℓ]
    exact dvd_add (map_dvd (mapRingHom Complex.ofRealHom) hre)
      (dvd_mul_of_dvd_right (map_dvd (mapRingHom Complex.ofRealHom) him) _)
  exact (separable_map Complex.ofRealHom).mp ((linePolynomial_separable hq hab).of_dvd hdvd)

end PolynomialSystems
