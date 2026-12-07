import Mathlib.Basic.Sign.Basic
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmQuery
import SchubertSandwich.PolynomialSystems.Elimination.OrderedSturmSquarefree

/-! # Sturm–Tarski sums for arbitrary univariate tests -/
namespace PolynomialSystems

open Polynomial

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- The integer sign of an ordered-field value. -/
def integerValueSign (x : K) : ℤ :=
  if x = 0 then 0 else if 0 < x then 1 else -1

/-- Integer signs multiply. -/
theorem integerValueSign_mul (x y : K) :
    integerValueSign (x * y) = integerValueSign x * integerValueSign y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
    <;> rcases lt_trichotomy y 0 with hy | rfl | hy
    <;> simp [integerValueSign, *, lt_asymm, mul_pos_of_neg_of_neg, mul_neg_of_neg_of_pos,
      mul_neg_of_pos_of_neg, ne_of_gt, ne_of_lt]

noncomputable section

/-- The signed query computed by removing repeated roots and zero tests,
then taking the two endpoint variations of the signed remainder chain. -/
def orderedTarskiQuery (p g : Polynomial K) : ℤ :=
  let q := nonzeroTestPolynomial (squarefreeQueryPolynomial p) g
  let chain := sturmSeq q (q.derivative * g)
  (signVariation (chain.map fun f =>
      orderedEvaluationSign ((-1) ^ f.natDegree * f.leadingCoeff)) : ℤ) -
    signVariation (chain.map fun f => orderedEvaluationSign f.leadingCoeff)

/-- The query equals the sum of the test signs over all distinct roots. -/
theorem orderedTarskiQuery_eq [IsRealClosed K] (hK : RealAlgebraicSets.HasQuadraticFactors K)
    {p : Polynomial K} (hp : p ≠ 0) (g : Polynomial K) :
    orderedTarskiQuery p g = ∑ x ∈ p.roots.toFinset, integerValueSign (g.eval x) := by
  classical
  let f := squarefreeQueryPolynomial p
  let q := nonzeroTestPolynomial f g
  have hsep : f.Separable := separable_squarefreeQueryPolynomial hp
  obtain ⟨hq, hcop, hroot⟩ := nonzeroTestPolynomial_spec (g := g) hsep
  have hq' : q.Separable := hq
  have hEq : q.roots.toFinset = (p.roots.toFinset).filter (fun x => g.eval x ≠ 0) := by
    ext x
    simp only [Multiset.mem_toFinset, Finset.mem_filter, mem_roots hq'.ne_zero, mem_roots hp]
    exact (hroot x).trans (and_congr_left fun _ => isRoot_squarefreeQueryPolynomial_iff hp x)
  unfold orderedTarskiQuery
  change _ = ∑ x ∈ p.roots.toFinset, integerValueSign (g.eval x)
  rw [ordered_sturm_query_separable hK hq.ne_zero hq hcop, hEq]
  calc
    _ = ∑ x ∈ p.roots.toFinset with g.eval x ≠ 0, integerValueSign (g.eval x) := by
      apply Finset.sum_congr rfl
      intro x hx
      simp only [integerValueSign, ite_eq_right (Finset.mem_filter.mp hx).2]
    _ = _ := Finset.sum_subset (Finset.filter_subset _ _) (fun x hx hnot => by
      have hz : g.eval x = 0 := by
        by_contra h
        exact hnot (Finset.mem_filter.mpr ⟨hx, h⟩)
      simp [integerValueSign, hz])

end

end PolynomialSystems
