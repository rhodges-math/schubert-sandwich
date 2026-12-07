import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmRemainderPrograms
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmSampling
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmTarski

/-! # Coefficient programs for sample polynomials and signed root queries -/
namespace PolynomialSystems

open Polynomial

namespace OrderedFieldExpr

variable {n : ℕ}

private def absExpr (e : OrderedFieldExpr n) : OrderedFieldExpr n :=
  .select .lt e (.neg e) e

private theorem eval_absExpr {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (e : OrderedFieldExpr n) (x : Fin n → K) : (absExpr e).eval x = |e.eval x| := by
  by_cases h : e.eval x < 0
  · simp [absExpr, eval, signTestInField, h, abs_of_neg h]
  · simp [absExpr, eval, signTestInField, h, abs_of_nonneg (le_of_not_gt h)]

private def maxExpr (e f : OrderedFieldExpr n) : OrderedFieldExpr n :=
  .select .lt (.add e (.neg f)) f e

private theorem eval_maxExpr {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (e f : OrderedFieldExpr n) (x : Fin n → K) :
    (maxExpr e f).eval x = max (e.eval x) (f.eval x) := by
  by_cases h : e.eval x < f.eval x
  · simp [maxExpr, eval, signTestInField, ← sub_eq_add_neg, sub_neg.mpr h, max_eq_right h.le]
  · simp [maxExpr, eval, signTestInField, ← sub_eq_add_neg, h, max_eq_left (le_of_not_gt h)]

private def maxRange (f : ℕ → OrderedFieldExpr n) : ℕ → OrderedFieldExpr n
  | 0 => .constant 0
  | i + 1 => maxExpr (maxRange f i) (f i)

private theorem eval_maxRange_spec {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f : ℕ → OrderedFieldExpr n) (x : Fin n → K) (r : ℕ) :
    let b := (maxRange f r).eval x
    0 ≤ b ∧ (∀ i < r, (f i).eval x ≤ b) ∧ (b = 0 ∨ ∃ i < r, b = (f i).eval x) := by
  induction r with
  | zero => simp [maxRange, eval]
  | succ r ih =>
    obtain ⟨hz, hs, he⟩ := ih
    dsimp only [maxRange]
    rw [eval_maxExpr]
    refine ⟨hz.trans (le_max_left _ _), ?_, ?_⟩
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
      · exact (hs i hi).trans (le_max_left _ _)
      · exact le_max_right _ _
    · cases le_total ((maxRange f r).eval x) ((f r).eval x) with
      | inl h => exact Or.inr ⟨r, Nat.lt_succ_self _, max_eq_right h⟩
      | inr h =>
        rw [max_eq_left h]
        exact he.imp id (fun ⟨j, hj, heq⟩ => ⟨j, hj.trans (Nat.lt_succ_self _), heq⟩)

end OrderedFieldExpr

namespace CoefficientProgram

variable {n D E : ℕ}

private def oneProgram : CoefficientProgram n D := monomialProgram 0 (.constant 1)

private theorem polynomial_oneProgram {K : Type*} [Field K] [LinearOrder K]
    (x : Fin n → K) : (oneProgram (n := n) (D := D)).polynomial x = 1 := by
  simp [oneProgram, OrderedFieldExpr.eval]

/-- Divide a polynomial by the gcd with its derivative. -/
def squarefree (p : CoefficientProgram n D) : CoefficientProgram n D :=
  (p.divide (p.gcd p.derivative)).1

/-- The squarefree program realizes the squarefree part of its input polynomial. -/
@[simp] theorem polynomial_squarefree {K : Type*} [Field K] [LinearOrder K]
    (p : CoefficientProgram n D) (x : Fin n → K) :
    p.squarefree.polynomial x = squarefreeQueryPolynomial (p.polynomial x) := by
  unfold squarefree squarefreeQueryPolynomial
  have h := congrArg Prod.fst (divide_eval p (p.gcd p.derivative) x)
  simpa only [polynomial_gcd, polynomial_derivative] using h

private def cauchyAtDegree (q : CoefficientProgram n D) (d : Fin (D + 1)) :
    OrderedFieldExpr n :=
  .add (.constant 1) (OrderedFieldExpr.maxRange
    (fun i => .absExpr (.mul (q.coefficientAt i) (.inv (q d)))) d.val)

private def cauchyBound (q : CoefficientProgram n D) : OrderedFieldExpr n :=
  q.selectDegree (cauchyAtDegree q) (.constant 1)

private theorem cauchyBound_eval {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (q : CoefficientProgram n D) (x : Fin n → K) (hq : q.polynomial x ≠ 0) :
    (q.cauchyBound).eval x = cauchyRootBound (q.polynomial x) := by
  unfold cauchyBound
  rw [selectDegree_eval_ne_zero _ _ _ _ hq]
  let qP := q.polynomial x
  let d : Fin (D + 1) := ⟨qP.natDegree, Nat.lt_succ_of_le (q.natDegree_polynomial_le x)⟩
  let f (i : ℕ) := OrderedFieldExpr.absExpr (.mul (q.coefficientAt i) (.inv (q d)))
  let b := (OrderedFieldExpr.maxRange f d.val).eval x
  change (OrderedFieldExpr.constant 1).eval x + b = cauchyRootBound qP
  simp only [OrderedFieldExpr.eval, Int.cast_one]
  have h (i : ℕ) : (f i).eval x = |qP.coeff i / qP.leadingCoeff| := by
    simp only [f, OrderedFieldExpr.eval_absExpr, OrderedFieldExpr.eval, coefficientAt_eval,
      ← coeff_polynomial q x d, d, qP, coeff_natDegree, div_eq_mul_inv]
  obtain ⟨hz, hmax, hattain⟩ := OrderedFieldExpr.eval_maxRange_spec f x d.val
  symm
  apply cauchyRootBound_eq_of_max_ratio qP hz
  · intro i hi
    rw [← h i]
    exact hmax i hi
  · exact hattain.imp id (fun ⟨i, hi, heq⟩ => ⟨i, hi, heq.trans (h i)⟩)

private def linearProgram (h : OrderedFieldExpr n) : CoefficientProgram n 1 :=
  (monomialProgram 1 (.constant 1)).add (monomialProgram 0 h)

private theorem linearProgram_eval {K : Type*} [Field K] [LinearOrder K]
    (h : OrderedFieldExpr n) (x : Fin n → K) :
    (linearProgram h).polynomial x = X + C (h.eval x) := by
  simp [linearProgram, OrderedFieldExpr.eval, ← C_mul_X_pow_eq_monomial]

private def nonzeroDerivative (q : CoefficientProgram n D) : CoefficientProgram n D :=
  fun i => q.derivative.selectDegree (fun _ => q.derivative i) (oneProgram i)

private theorem polynomial_nonzeroDerivative {K : Type*} [Field K] [LinearOrder K]
    (q : CoefficientProgram n D) (x : Fin n → K) :
    (q.nonzeroDerivative).polynomial x =
      if (q.polynomial x).derivative = 0 then 1 else (q.polynomial x).derivative := by
  by_cases h : q.derivative.polynomial x = 0
  · have he : (q.polynomial x).derivative = 0 := (polynomial_derivative q x).symm.trans h
    rw [ite_eq_left he, ← polynomial_oneProgram (D := D) x]
    apply polynomial_eq_of_coeff_eq _ _ (natDegree_polynomial_le _ _)
    intro i
    exact (selectDegree_eval_zero _ _ _ _ h).trans (coeff_polynomial _ _ _).symm
  · rw [← polynomial_derivative, ite_eq_right h]
    apply polynomial_eq_of_coeff_eq _ _ (natDegree_polynomial_le _ _)
    intro i
    exact (selectDegree_eval_ne_zero _ _ _ _ h).trans (coeff_polynomial _ _ _).symm

/-- The sampling polynomial is a finite computation on the coefficients. -/
def samplingPolynomial (p : CoefficientProgram n D) : CoefficientProgram n (D + D + 1 + 1) :=
  let q := p.squarefree
  let h := q.cauchyBound
  ((q.mul q.nonzeroDerivative).mul (linearProgram (.neg h))).mul (linearProgram h)

/-- The program for sample roots represents the same sampling polynomial. -/
theorem polynomial_samplingPolynomial {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p : CoefficientProgram n D) (x : Fin n → K) (hp : p.polynomial x ≠ 0) :
    p.samplingPolynomial.polynomial x = orderedSamplingPolynomial (p.polynomial x) := by
  have hq : p.squarefree.polynomial x ≠ 0 := by
    rw [polynomial_squarefree]
    exact squarefreeQueryPolynomial_ne_zero hp
  simp only [samplingPolynomial, polynomial_mul, polynomial_nonzeroDerivative, linearProgram_eval,
    OrderedFieldExpr.eval, cauchyBound_eval _ _ hq, polynomial_squarefree,
      orderedSamplingPolynomial,
    map_neg, sub_eq_add_neg]

/-- The signed root query is computed by one scalar field expression. -/
def tarskiQuery (p : CoefficientProgram n D) (test : CoefficientProgram n E) : OrderedFieldExpr n :=
  let cap := max D E
  let test' := test.resize cap
  let sq := (p.resize cap).squarefree
  let q := (sq.divide (sq.gcd test')).1
  let q' := q.resize (cap + cap)
  let next := q.derivative.mul test'
  .add (q'.endpointVariation true next) (.neg (q'.endpointVariation false next))

/-- Evaluating the scalar query yields the integer Sturm–Tarski sum embedded in the field. -/
theorem tarskiQuery_eval {K : Type*} [Field K] [LinearOrder K]
    (p : CoefficientProgram n D) (test : CoefficientProgram n E) (x : Fin n → K) :
    (p.tarskiQuery test).eval x = (orderedTarskiQuery (p.polynomial x)
      (test.polynomial x) : K) := by
  have hp : (p.polynomial x).natDegree ≤ max D E := (p.natDegree_polynomial_le x).trans
    (le_max_left _ _)
  have ht : (test.polynomial x).natDegree ≤ max D E := (test.natDegree_polynomial_le x).trans
    (le_max_right _ _)
  let cap := max D E
  let sq := (p.resize cap).squarefree
  let test' := test.resize cap
  let q := (sq.divide (sq.gcd test')).1
  have hq : (q.polynomial x).natDegree ≤ cap + cap :=
    (q.natDegree_polynomial_le x).trans (Nat.le_add_right _ _)
  have he : q.polynomial x = nonzeroTestPolynomial
      (squarefreeQueryPolynomial (p.polynomial x)) (test.polynomial x) := by
    have hd := congrArg Prod.fst (divide_eval sq (sq.gcd test') x)
    simpa only [q, polynomial_gcd, sq, test', polynomial_squarefree, cap,
      polynomial_resize _ _ _ hp, polynomial_resize _ _ _ ht, nonzeroTestPolynomial] using hd
  have ht' : test'.polynomial x = test.polynomial x := polynomial_resize _ _ _ ht
  change ((q.resize (cap + cap)).endpointVariation true (q.derivative.mul test')).eval x +
      -((q.resize (cap + cap)).endpointVariation false (q.derivative.mul test')).eval x = _
  simp only [endpointVariation_eval, polynomial_resize _ _ _ hq, polynomial_mul,
    polynomial_derivative, ht', he, ite_true, Bool.false_eq_true, ite_false]
  simp only [orderedTarskiQuery, sub_eq_add_neg, Int.cast_add, Int.cast_neg, Int.cast_natCast]

end CoefficientProgram

end PolynomialSystems
