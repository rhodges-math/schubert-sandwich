import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Symbolic.Gcd
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Polynomials.Poly.Signs
import Mathlib.Data.List.Range

/-! # Degree scans using polynomial coefficient signs -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

namespace SymbolicSturmRow

variable {R : Type*} [CommRing R]

/-- A degree scan reads numerator coefficients, since the common denominator
is known to be nonzero at each valid specialization. -/
def scanDegree (sign : R → Option Bool) (a : SymbolicSturmRow R) : ℕ → Option ℕ
  | 0 => if (sign (a.numerator.coeff 0)).isSome then some 0 else none
  | n + 1 => if (sign (a.numerator.coeff (n + 1))).isSome then some (n + 1) else scanDegree sign a n

private theorem isSome_evaluationSign (x : ℝ) :
    (evaluationSign x).isSome = true ↔ x ≠ 0 := by
  by_cases h : x = 0 <;> simp [evaluationSign, h]

/-- Coefficient flags agree with those of the specialized polynomial even for
negative denominators. -/
theorem coefficientFlag_spec (f : R →+* ℝ) (a : SymbolicSturmRow R)
    (ha : f a.denominator ≠ 0) (j : ℕ) :
    (evaluationSign (f (a.numerator.coeff j))).isSome = true ↔
      (a.specialize f).coeff j ≠ 0 := by
  rw [isSome_evaluationSign, ← coeff_map, numerator_map f a ha, coeff_C_mul, mul_ne_zero_iff]
  exact and_iff_right ha

/-- Scanning the specialized coefficient signs gives no degree for zero and the true degree
otherwise. -/
theorem scanDegree_spec (f : R →+* ℝ) (a : SymbolicSturmRow R)
    (ha : f a.denominator ≠ 0) (cap : ℕ) (hcap : (a.specialize f).natDegree ≤ cap) :
    scanDegree (evaluationSign ∘ f) a cap =
      if a.specialize f = 0 then none else some (a.specialize f).natDegree := by
  let p := a.specialize f
  have hFlag (j : ℕ) : ((evaluationSign ∘ f) (a.numerator.coeff j)).isSome =
      decide (p.coeff j ≠ 0) := by
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq]
    exact coefficientFlag_spec f a ha j
  by_cases hp : p = 0
  · have hz (j : ℕ) : ((evaluationSign ∘ f) (a.numerator.coeff j)).isSome = false := by
      rw [hFlag, hp, coeff_zero]
      exact decide_eq_false (not_not_intro rfl)
    have h (c : ℕ) : scanDegree (evaluationSign ∘ f) a c = none := by
      induction c with
      | zero => simp only [scanDegree, hz, Bool.false_eq_true, ite_false]
      | succ n ih => simp only [scanDegree, hz, Bool.false_eq_true, ite_false, ih]
    change _ = if p = 0 then _ else _
    exact (h cap).trans (ite_eq_left hp).symm
  have hlead : p.coeff p.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hp
  change scanDegree (evaluationSign ∘ f) a cap = (if p = 0 then none else some p.natDegree)
  rw [ite_eq_right hp]
  induction cap with
  | zero =>
    have hzero : p.natDegree = 0 := Nat.eq_zero_of_le_zero hcap
    have hflag : ((evaluationSign ∘ f) (a.numerator.coeff 0)).isSome = true := by
      rw [hFlag, ← hzero, decide_eq_true hlead]
    simp only [scanDegree, hflag, hzero, ite_true]
  | succ n ih =>
    by_cases hd : p.natDegree = n + 1
    · have hflag : ((evaluationSign ∘ f) (a.numerator.coeff (n + 1))).isSome = true := by
        rw [hFlag, ← hd, decide_eq_true hlead]
      simp only [scanDegree, hflag, hd, ite_true]
    have hlt : p.natDegree < n + 1 := lt_of_le_of_ne hcap hd
    have hz : ((evaluationSign ∘ f) (a.numerator.coeff (n + 1))).isSome = false := by
      rw [hFlag, coeff_eq_zero_of_natDegree_lt hlt]
      exact decide_eq_false (not_not_intro rfl)
    simp only [scanDegree, hz, Bool.false_eq_true, ite_false]
    exact ih (Nat.le_of_lt_succ hlt)

/-- One pass over the degree pivots keeps the active tags in descending order. -/
noncomputable def scanPivots (sign : R → Option Bool) (a b : SymbolicSturmRow R)
    (m n : ℕ) : List ℕ :=
  (List.range (m + 1)).reverse.filter fun j => (sign (a.pivotTest b m n j)).isSome

/-- At the true specialized degrees, the pivot scan yields the Sturm sequence's degree list. -/
theorem scanPivots_spec (f : R →+* ℝ) (a b : SymbolicSturmRow R)
    (ha : f a.denominator ≠ 0) (hb : f b.denominator ≠ 0) :
    let p := a.specialize f
    let q := b.specialize f
    scanPivots (evaluationSign ∘ f) a b p.natDegree q.natDegree = sturmDegreeList p q := by
  intro p q
  unfold scanPivots sturmDegreeList
  congr 1
  funext j
  apply Bool.eq_iff_iff.mpr
  change (evaluationSign (f (a.pivotTest b p.natDegree q.natDegree j))).isSome = true ↔ _
  rw [isSome_evaluationSign]
  exact pivotTest_spec f a b j ha hb

/-- The common-factor scan reads the first nonzero candidate in increasing degree. -/
noncomputable def scanCommonFactor (sign : R → Option Bool) (a b : SymbolicSturmRow R)
    (m n : ℕ) (qZero : Bool) : Option ℕ :=
  (List.range' 0 (m + 1)).find? fun j => (sign (a.commonFactorTest b m n j qZero)).isSome

/-- For a nonzero first input, the common-factor scan yields the degree of the specialized gcd. -/
theorem scanCommonFactor_spec (f : R →+* ℝ) (a b : SymbolicSturmRow R)
    (ha : f a.denominator ≠ 0) (hb : f b.denominator ≠ 0) (hp : a.specialize f ≠ 0) :
    let p := a.specialize f
    let q := b.specialize f
    let d := EuclideanDomain.gcd p q
    scanCommonFactor (evaluationSign ∘ f) a b p.natDegree q.natDegree (decide (q = 0)) =
      some d.natDegree := by
  intro p q d
  let flag := fun j =>
    (evaluationSign (f (a.commonFactorTest b p.natDegree q.natDegree j (decide (q = 0))))).isSome
  have hG := specialize_commonFactor f a b ha hb hp
  have hdeg : d.natDegree ≤ p.natDegree :=
    natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left p q) hp
  change (List.range' 0 (p.natDegree + 1)).find? flag = _
  apply List.find?_range'_eq_some.mpr
  refine ⟨(isSome_evaluationSign _).mpr hG.1, ?_, ?_⟩
  · simp only [List.mem_range'_1, Nat.zero_le, Nat.zero_add, true_and]
    exact Nat.lt_succ_of_le hdeg
  · intro j _ hj
    cases he : flag j with
    | false => simp
    | true => exact (hG.2.1 j hj ((isSome_evaluationSign _).mp he)).elim

end SymbolicSturmRow

end PolynomialSystems
