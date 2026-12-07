import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmSignProfiles
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmSamplingPrograms
import Mathlib.Data.Fintype.EquivFin

/-! # Existential elimination for univariate coefficient programs -/
namespace PolynomialSystems

open Polynomial Finset SignType

namespace OrderedFieldExpr

variable {n : ℕ}

/-- Add a finite tuple of expressions in index order. -/
def sumFin : {m : ℕ} → (Fin m → OrderedFieldExpr n) → OrderedFieldExpr n
  | 0, _ => .constant 0
  | m + 1, f => .add (sumFin (f ∘ Fin.castSucc)) (f (Fin.last m))

/-- Evaluating a finite tuple sum gives the sum of the evaluated entries. -/
@[simp] theorem eval_sumFin {K : Type*} [Field K] [LinearOrder K]
    {m : ℕ} (f : Fin m → OrderedFieldExpr n) (x : Fin n → K) :
    (sumFin f).eval x = ∑ i, (f i).eval x := by
  induction m with
  | zero => simp [sumFin, eval]
  | succ m ih =>
    rw [sumFin, eval, ih, Fin.sum_univ_castSucc]
    rfl

end OrderedFieldExpr

namespace CoefficientProgram

variable {n D m : ℕ}

private def productPrograms : {m : ℕ} → (Fin m → CoefficientProgram n D) →
    CoefficientProgram n (D * m)
  | 0, _ => monomialProgram 0 (.constant 1)
  | m + 1, p => (productPrograms (p ∘ Fin.castSucc)).mul (p (Fin.last m))

private theorem eval_productPrograms {K : Type*} [Field K] [LinearOrder K]
    (p : Fin m → CoefficientProgram n D) (x : Fin n → K) :
    (productPrograms p).polynomial x = ∏ i, (p i).polynomial x := by
  induction m with
  | zero => simp [productPrograms, OrderedFieldExpr.eval]
  | succ m ih =>
    rw [productPrograms, polynomial_mul, ih, Fin.prod_univ_castSucc]
    rfl

private def powerProgram (p : CoefficientProgram n D) : (r : ℕ) → CoefficientProgram n (D * r)
  | 0 => monomialProgram 0 (.constant 1)
  | r + 1 => (powerProgram p r).mul p

private theorem eval_powerProgram {K : Type*} [Field K] [LinearOrder K]
    (p : CoefficientProgram n D) (r : ℕ) (x : Fin n → K) :
    (powerProgram p r).polynomial x = (p.polynomial x) ^ r := by
  induction r with
  | zero => simp [powerProgram, OrderedFieldExpr.eval]
  | succ r ih => rw [powerProgram, polynomial_mul, ih, pow_succ]

private def nonzeroFactor (p : CoefficientProgram n D) : CoefficientProgram n D :=
  fun i => p.selectDegree (fun _ => p i) (monomialProgram 0 (.constant 1) i)

private theorem eval_nonzeroFactor {K : Type*} [Field K] [LinearOrder K]
    (p : CoefficientProgram n D) (x : Fin n → K) :
    p.nonzeroFactor.polynomial x = if p.polynomial x = 0 then 1 else p.polynomial x := by
  by_cases h : p.polynomial x = 0
  · rw [ite_eq_left h]
    have hone : (monomialProgram (n := n) (D := D) 0 (.constant 1)).polynomial x = 1 := by
      simp [OrderedFieldExpr.eval]
    rw [← hone]
    apply polynomial_eq_of_coeff_eq _ _ (natDegree_polynomial_le _ _)
    intro i
    exact (selectDegree_eval_zero _ _ _ _ h).trans (coeff_polynomial _ _ _).symm
  · rw [ite_eq_right h]
    apply polynomial_eq_of_coeff_eq _ _ (p.natDegree_polynomial_le x)
    intro i
    exact (selectDegree_eval_ne_zero _ _ _ _ h).trans (p.coeff_polynomial x i).symm

private def momentTest (p : Fin m → CoefficientProgram n D) (power : Fin m → Fin 3) :
    CoefficientProgram n ((D * 2) * m) :=
  productPrograms (fun i => (powerProgram (p i) (power i).val).resize (D * 2))

private theorem eval_momentTest {K : Type*} [Field K] [LinearOrder K]
    (p : Fin m → CoefficientProgram n D) (power : Fin m → Fin 3) (x : Fin n → K) :
    (momentTest p power).polynomial x = ∏ i, ((p i).polynomial x) ^ (power i).val := by
  rw [momentTest, eval_productPrograms]
  apply Finset.prod_congr rfl
  intro i _
  rw [polynomial_resize, eval_powerProgram]
  exact (natDegree_polynomial_le _ _).trans (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ
    (power i).isLt))

/-- Compute the scaled sign-profile count as a finite field expression. -/
noncomputable def profileProgram (p : Fin m → CoefficientProgram n D)
    (pattern : Fin m → SignType) : OrderedFieldExpr n :=
  let sample := (productPrograms (fun i => nonzeroFactor (p i))).samplingPolynomial
  let e := (Fintype.equivFin (Fin m → Fin 3)).symm
  OrderedFieldExpr.sumFin (fun j =>
    .mul (.constant (∏ i, indicatorCoefficient (pattern i) (e j i)))
      (sample.tarskiQuery (momentTest p (e j))))

/-- The expression agrees with the signed-query formula for the profile. -/
theorem eval_profileProgram {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p : Fin m → CoefficientProgram n D) (pattern : Fin m → SignType) (x : Fin n → K) :
    (profileProgram p pattern).eval x = (signProfileWeight (fun i =>
      (p i).polynomial x) pattern : K) := by
  let product := productPrograms (fun i => nonzeroFactor (p i))
  have he : product.polynomial x = nonzeroSignProduct (fun i => (p i).polynomial x) := by
    simp [product, eval_productPrograms, eval_nonzeroFactor, nonzeroSignProduct]
  have hp : product.polynomial x ≠ 0 := by
    rw [he]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => by by_cases hz : (p i).polynomial x = 0 <;>
      simp [hz])
  let e := (Fintype.equivFin (Fin m → Fin 3)).symm
  unfold profileProgram signProfileWeight
  simp only [OrderedFieldExpr.eval_sumFin, OrderedFieldExpr.eval, tarskiQuery_eval,
    eval_momentTest, Int.cast_sum, Int.cast_mul]
  apply Fintype.sum_equiv e
  intro j
  rw [polynomial_samplingPolynomial _ _ hp, he]

end CoefficientProgram

private theorem signTest_sign {K : Type*} [Field K] [LinearOrder K]
    (test : SignTest) (x : K) : signTestInField test (sign x) ↔ signTestInField test x := by
  cases test
  · exact not_le.symm.trans (sign_nonneg_iff.not.trans not_le)
  · exact sign_nonpos_iff
  · exact sign_eq_zero_iff
  · exact sign_eq_zero_iff.not
  · exact sign_nonneg_iff
  · exact not_le.symm.trans (sign_nonpos_iff.not.trans not_le)

/-- The existential quantifier over the displayed univariate polynomials
can be eliminated by testing all satisfying sign profiles. -/
noncomputable def eliminateUnivariate {n m D : ℕ} (p : Fin m → CoefficientProgram n D)
    (tests : Fin m → SignTest) (body : SignFormula m) : PolynomialSignTree n := by
  classical
  exact .disjoin ((Finset.univ.filter (fun pattern : Fin m → SignType =>
    body.holds (fun i => signTestInField (tests i) (pattern i)))).toList.map
    (fun pattern => (CoefficientProgram.profileProgram p pattern).signFormula .gt))

/-- The eliminated formula works in every ordered real closed field
admitting the degree-two factorization property. -/
theorem eliminateUnivariate_holds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [IsRealClosed K] (hK : RealAlgebraicSets.HasQuadraticFactors K) {n m D : ℕ}
    (p : Fin m → CoefficientProgram n D) (tests : Fin m → SignTest) (body : SignFormula m)
    (x : Fin n → K) :
    (eliminateUnivariate p tests body).holds x ↔
      ∃ t : K, body.holds (fun i => signTestInField (tests i) ((p i).polynomial x |>.eval t)) := by
  classical
  simp only [eliminateUnivariate, PolynomialSignTree.holds_disjoin, List.mem_map,
    Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, ⟨pattern, hpattern, rfl⟩, hpos⟩
    rw [OrderedFieldExpr.signFormula_holds, signTestInField, CoefficientProgram.eval_profileProgram,
      Int.cast_pos] at hpos
    obtain ⟨t, ht⟩ := (signProfileWeight_pos_iff hK _ _).mp hpos
    refine ⟨t, ?_⟩
    convert hpattern using 1
    funext i
    have htest := signTest_sign (tests i) ((p i).polynomial x |>.eval t)
    rw [ht i] at htest
    exact propext htest.symm
  · rintro ⟨t, ht⟩
    let pattern (i : Fin m) := sign ((p i).polynomial x |>.eval t)
    have hpattern : body.holds (fun i => signTestInField (tests i) (pattern i)) := by
      convert ht using 1
      funext i
      exact propext (signTest_sign (tests i) _)
    refine ⟨_, ⟨pattern, hpattern, rfl⟩, ?_⟩
    rw [OrderedFieldExpr.signFormula_holds, signTestInField, CoefficientProgram.eval_profileProgram,
      Int.cast_pos]
    exact (signProfileWeight_pos_iff hK _ _).mpr ⟨t, fun _ => rfl⟩

end PolynomialSystems
