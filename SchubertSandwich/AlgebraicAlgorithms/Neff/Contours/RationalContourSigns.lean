
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Rational.TaylorPanel
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Contours.TriangleVariation
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmVariation
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.RationalSturm

/-! # Rational forms of the affine component polynomials and sign evaluations -/

namespace PolynomialSystems

open Complex Polynomial Finset
open scoped Polynomial BigOperators

/-- Pull back along the same affine complex line using rational coordinates. -/
noncomputable def rationalLinePolynomial (q : GaussianRational[X]) (a b : GaussianRational) :
    GaussianRational[X] :=
  q.comp (C a + C (b - a) * X)

/-- The exact rational affine polynomial embeds into the complex affine polynomial. -/
theorem rationalLinePolynomial_map (q : GaussianRational[X]) (a b : GaussianRational) :
    (rationalLinePolynomial q a b).map GaussianRational.toComplex =
      linePolynomial (q.map GaussianRational.toComplex)
        (GaussianRational.toComplex a) (GaussianRational.toComplex b) := by
  simp only [rationalLinePolynomial, linePolynomial, Polynomial.map_comp, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_sub, map_C, map_sub, map_X]

/-- Select one rational coordinate from every coefficient of a Gaussian-rational polynomial. -/
noncomputable def rationalComponentPolynomial (p : GaussianRational[X]) (imag : Bool) : ℚ[X] :=
  ∑ j ∈ range (p.natDegree + 1),
    monomial j (if imag then (p.coeff j).im else (p.coeff j).re)

/-- Selecting a rational component acts coefficientwise on a Gaussian rational polynomial. -/
theorem rationalComponentPolynomial_coeff (p : GaussianRational[X]) (imag : Bool) (j : ℕ) :
    (rationalComponentPolynomial p imag).coeff j =
      if imag then (p.coeff j).im else (p.coeff j).re := by
  classical
  rw [rationalComponentPolynomial, finsetSum_coeff]
  by_cases h : j ≤ p.natDegree
  · rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      exact coeff_monomial_of_ne _ hi.symm
    · simp [Finset.mem_range, Nat.lt_succ_of_le h]
  · have hzero : p.coeff j = 0 := coeff_eq_zero_of_natDegree_lt (lt_of_not_ge h)
    rw [hzero]
    cases imag <;> simp only [Bool.false_eq_true, ite_true, ite_false, QuadraticAlgebra.re_zero,
      QuadraticAlgebra.im_zero]
    all_goals
      apply Finset.sum_eq_zero
      intro i hi
      exact coeff_monomial_of_ne _ (by have hl := Finset.mem_range.mp hi; omega)

/-- The rational real and imaginary component coefficients cast to the
component polynomials used in the complex contour proof. -/
theorem rationalComponentPolynomial_map (p : GaussianRational[X]) (imag : Bool) :
    (rationalComponentPolynomial p imag).map (Rat.castHom ℝ) =
      componentPolynomial (p.map GaussianRational.toComplex) imag := by
  ext j
  cases imag <;>
    simp [coeff_map, rationalComponentPolynomial_coeff, componentPolynomial_coeff]

/-- The rational Sturm signs are the real Sturm signs of the cast polynomials. -/
theorem orderedSturmSignList_ratCast (p q : ℚ[X]) (x : ℚ) :
    orderedSturmSignList p q x =
      sturmSignList (p.map (Rat.castHom ℝ)) (q.map (Rat.castHom ℝ)) x := by
  unfold orderedSturmSignList sturmSignList
  rw [sturmSeq_map, List.map_map]
  apply List.map_congr_left
  intro r _
  have he : (r.map (Rat.castHom ℝ)).eval (x : ℝ) = (↑(r.eval x) : ℝ) :=
    Polynomial.eval_map_apply (Rat.castHom ℝ) x
  simp only [Function.comp_apply, he, orderedEvaluationSign, evaluationSign,
    Rat.cast_eq_zero, Rat.cast_pos]

/-- Reducing the second component before beginning the chain commutes with casting. -/
theorem neffSturmSecond_ratCast (p q : ℚ[X]) :
    (if p.degree < q.degree then (q % p).map (Rat.castHom ℝ) else q.map (Rat.castHom ℝ)) =
      neffSturmSecond (p.map (Rat.castHom ℝ)) (q.map (Rat.castHom ℝ)) := by
  simp only [neffSturmSecond, degree_map, Polynomial.map_mod]

end PolynomialSystems
