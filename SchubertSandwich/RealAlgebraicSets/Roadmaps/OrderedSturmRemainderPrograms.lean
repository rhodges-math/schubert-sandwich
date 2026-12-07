import SchubertSandwich.PolynomialSystems.Roadmaps.OrderedSturmArithmeticPrograms
import SchubertSandwich.PolynomialSystems.Roadmaps.OrderedSturmDivisionPrograms
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmVariation

/-! # Signed Euclidean calculations by bounded field programs -/
namespace PolynomialSystems

open Polynomial

namespace CoefficientProgram

variable {n D : ℕ}

private def gcdRounds : ℕ → CoefficientProgram n D → CoefficientProgram n D →
    CoefficientProgram n D
  | 0, _, q => q
  | rounds + 1, p, q =>
    let next := gcdRounds rounds (q.divide p).2 p
    fun i => p.selectDegree (fun _ => next i) (q i)

private theorem eval_gcdRounds {K : Type*} [Field K] [LinearOrder K] (x : Fin n → K)
    (rounds : ℕ) (p q : CoefficientProgram n D) (hp : (p.polynomial x).degree < (rounds : ℕ)) :
    (gcdRounds rounds p q).polynomial x = EuclideanDomain.gcd (p.polynomial x)
      (q.polynomial x) := by
  induction rounds generalizing p q with
  | zero =>
    have hz : p.polynomial x = 0 := by
      ext i
      rw [coeff_zero]
      exact (degree_lt_iff_coeff_zero _ 0).mp hp i (Nat.zero_le i)
    simp [gcdRounds, hz]
  | succ rounds ih =>
    by_cases hz : p.polynomial x = 0
    · rw [hz, EuclideanDomain.gcd_zero_left]
      apply polynomial_eq_of_coeff_eq _ _ (q.natDegree_polynomial_le x)
      intro i
      exact (selectDegree_eval_zero _ _ _ _ hz).trans (coeff_polynomial q x i).symm
    · have hrem : ((q.divide p).2.polynomial x) = (q.polynomial x) % (p.polynomial x) :=
        congrArg Prod.snd (divide_eval q p x)
      have hdeg : ((q.divide p).2.polynomial x).degree < (rounds : ℕ) := by
        rw [hrem]
        apply (degree_mod_lt _ hz).trans_le
        rw [degree_eq_natDegree hz] at hp ⊢
        exact WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp hp))
      have heq := ih (q.divide p).2 p hdeg
      rw [hrem, ← EuclideanDomain.gcd_val] at heq
      rw [← heq]
      apply polynomial_eq_of_coeff_eq _ _ (natDegree_polynomial_le _ _)
      intro i
      exact (selectDegree_eval_ne_zero _ _ _ _ hz).trans (coeff_polynomial _ _ _).symm

/-- A fixed number of Euclidean steps suffices for the coefficient cap. -/
def gcd (p q : CoefficientProgram n D) : CoefficientProgram n D :=
  gcdRounds (D + 1) p q

/-- The greatest common divisor program realizes the polynomial greatest common divisor. -/
@[simp] theorem polynomial_gcd {K : Type*} [Field K] [LinearOrder K]
    (p q : CoefficientProgram n D) (x : Fin n → K) :
    (p.gcd q).polynomial x = EuclideanDomain.gcd (p.polynomial x) (q.polynomial x) := by
  apply eval_gcdRounds
  exact (degree_lt_iff_coeff_zero _ _).mpr (fun i hi =>
    coeff_eq_zero_of_natDegree_lt ((p.natDegree_polynomial_le x).trans_lt hi))

private def endpointLeading (negative : Bool) (p : CoefficientProgram n D) : OrderedFieldExpr n :=
  p.selectDegree (fun i =>
    if negative then .mul ((OrderedFieldExpr.constant (-1)).pow i.val) (p i) else p i)
    (.constant 0)

private theorem endpointLeading_eval_nonzero {K : Type*} [Field K] [LinearOrder K]
    (negative : Bool) (p : CoefficientProgram n D) (x : Fin n → K) (hp : p.polynomial x ≠ 0) :
    (endpointLeading negative p).eval x = if negative then
      (-1) ^ (p.polynomial x).natDegree * (p.polynomial x).leadingCoeff
      else (p.polynomial x).leadingCoeff := by
  unfold endpointLeading
  rw [selectDegree_eval_ne_zero _ _ _ _ hp]
  cases negative <;> simp only [Bool.false_eq_true, ite_false, ite_true, OrderedFieldExpr.eval,
    OrderedFieldExpr.eval_pow, ← coeff_polynomial, coeff_natDegree, Int.cast_neg, Int.cast_one]

private def signDisagreement (a b : OrderedFieldExpr n) : OrderedFieldExpr n :=
  .select .gt a (.select .gt b (.constant 0) (.constant 1))
    (.select .gt b (.constant 1) (.constant 0))

private theorem signDisagreement_eval {K : Type*} [Field K] [LinearOrder K]
    (a b : OrderedFieldExpr n) (x : Fin n → K) :
    (signDisagreement a b).eval x =
      ((if decide (0 < a.eval x) = decide (0 < b.eval x) then 0 else 1 : ℕ) : K) := by
  by_cases ha : 0 < a.eval x <;> by_cases hb : 0 < b.eval x <;>
    simp [signDisagreement, OrderedFieldExpr.eval, signTestInField, ha, hb]

private def endpointVariationRounds (negative : Bool) : ℕ → CoefficientProgram n D →
    CoefficientProgram n D → OrderedFieldExpr n
  | 0, _, _ => .constant 0
  | rounds + 1, p, q =>
    let rest := endpointVariationRounds negative rounds q (p.neg.divide q).2
    let count : OrderedFieldExpr n :=
      .add (signDisagreement (endpointLeading negative p) (endpointLeading negative q)) rest
    p.selectDegree (fun _ => q.selectDegree (fun _ => count) (.constant 0)) (.constant 0)

private def endpointCoeff {K : Type*} [Field K] (negative : Bool) (p : Polynomial K) : K :=
  if negative then (-1) ^ p.natDegree * p.leadingCoeff else p.leadingCoeff

private theorem endpointCoeff_ne_zero {K : Type*} [Field K]
    (negative : Bool) {p : Polynomial K} (hp : p ≠ 0) : endpointCoeff negative p ≠ 0 := by
  cases negative <;> simp [endpointCoeff, leadingCoeff_ne_zero.mpr hp]

private theorem signVariation_empty : signVariation [] = 0 := rfl

private theorem endpointVariationRounds_eval {K : Type*} [Field K] [LinearOrder K]
    (x : Fin n → K) (negative : Bool) (rounds : ℕ) (p q : CoefficientProgram n D)
    (hdeg : (q.polynomial x).degree < (rounds : ℕ)) :
    (endpointVariationRounds negative rounds p q).eval x =
      (signVariation ((sturmSeq (p.polynomial x) (q.polynomial x)).map
        (fun s => orderedEvaluationSign (endpointCoeff negative s))) : K) := by
  induction rounds generalizing p q with
  | zero =>
    have hz : q.polynomial x = 0 := by
      ext i
      rw [coeff_zero]
      exact (degree_lt_iff_coeff_zero _ 0).mp hdeg i (Nat.zero_le i)
    by_cases hp : p.polynomial x = 0 <;>
      simp [endpointVariationRounds, hz, hp, OrderedFieldExpr.eval, sturmSeq_cons,
        signVariation_empty, signVariation_singleton]
  | succ rounds ih =>
    by_cases hp : p.polynomial x = 0
    · rw [hp]
      simp only [endpointVariationRounds, selectDegree_eval_zero _ _ _ _ hp, OrderedFieldExpr.eval,
        Int.cast_zero, sturmSeq_zero_left, List.map_nil, signVariation_empty, Nat.cast_zero]
    by_cases hq : q.polynomial x = 0
    · rw [hq]
      simp [endpointVariationRounds, selectDegree_eval_ne_zero _ _ _ _ hp,
        selectDegree_eval_zero _ _ _ _ hq, OrderedFieldExpr.eval, sturmSeq_cons hp]
    have hrem : ((p.neg.divide q).2.polynomial x) = (-(p.polynomial x)) % (q.polynomial x) := by
      have hstep : ((p.neg.divide q).2.polynomial x) = (p.neg.polynomial x) % (q.polynomial x) :=
        congrArg Prod.snd (divide_eval p.neg q x)
      rw [polynomial_neg] at hstep
      exact hstep
    have hdeg' : ((p.neg.divide q).2.polynomial x).degree < (rounds : ℕ) := by
      rw [hrem]
      apply (degree_mod_lt _ hq).trans_le
      rw [degree_eq_natDegree hq] at hdeg ⊢
      exact WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ (WithBot.coe_lt_coe.mp hdeg))
    have hrec := ih q (p.neg.divide q).2 hdeg'
    rw [hrem] at hrec
    let a := endpointCoeff negative (p.polynomial x)
    let b := endpointCoeff negative (q.polynomial x)
    have ha : orderedEvaluationSign a = some (decide (0 < a)) := by
      simp [orderedEvaluationSign, a, endpointCoeff_ne_zero negative hp]
    have hb : orderedEvaluationSign b = some (decide (0 < b)) := by
      simp [orderedEvaluationSign, b, endpointCoeff_ne_zero negative hq]
    simp only [endpointVariationRounds, selectDegree_eval_ne_zero _ _ _ _ hp,
      selectDegree_eval_ne_zero _ _ _ _ hq, OrderedFieldExpr.eval, signDisagreement_eval,
      endpointLeading_eval_nonzero _ _ _ hp, endpointLeading_eval_nonzero _ _ _ hq, hrec]
    change ((if decide (0 < a) = decide (0 < b) then 0 else 1 : ℕ) : K) + _ = _
    rw [sturmSeq_cons hp, List.map_cons, sturmSeq_cons hq, List.map_cons]
    rw [show orderedEvaluationSign (endpointCoeff negative (p.polynomial x)) = _ from ha,
      show orderedEvaluationSign (endpointCoeff negative (q.polynomial x)) = _ from hb,
      signVariation_cons_pair, Nat.cast_add]

/-- Count endpoint sign changes by a bounded signed remainder computation. -/
def endpointVariation (negative : Bool) (p q : CoefficientProgram n D) : OrderedFieldExpr n :=
  endpointVariationRounds negative (D + 1) p q

/-- The coefficient program computes the signed chain variation at the
chosen endpoint infinity. -/
theorem endpointVariation_eval {K : Type*} [Field K] [LinearOrder K]
    (negative : Bool) (p q : CoefficientProgram n D) (x : Fin n → K) :
    (endpointVariation negative p q).eval x =
      (signVariation ((sturmSeq (p.polynomial x) (q.polynomial x)).map fun s =>
        orderedEvaluationSign (if negative then (-1) ^ s.natDegree * s.leadingCoeff
          else s.leadingCoeff)) : K) := by
  apply endpointVariationRounds_eval
  exact (degree_lt_iff_coeff_zero _ _).mpr (fun i hi =>
    coeff_eq_zero_of_natDegree_lt ((q.natDegree_polynomial_le x).trans_lt hi))

end CoefficientProgram

end PolynomialSystems
