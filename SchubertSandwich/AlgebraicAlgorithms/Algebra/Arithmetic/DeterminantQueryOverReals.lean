import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.PrefixSigns
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.DeterminantGcdInitial
import SchubertSandwich.PolynomialSystems.Elimination.OrderedSturmSquarefree
import SchubertSandwich.AlgebraicAlgorithms.Sturm.Queries.Query

/-! # Parallel determinant queries after specializing algebraic parameters -/

namespace PolynomialSystems

open Polynomial

variable {K : Type*} [Field K] [LinearOrder K]

/-- Separate the parallel degree mask and the signed leading-coefficient
calculation before reading the two endpoint variations. -/
noncomputable def determinantEndpointQuery (sign : K → Option Bool) (p q : Polynomial K) : ℤ :=
  if q = 0 then 0 else
    let degrees := sturmDegreeList p q
    let leading := sturmReconstructedLeading p q
    (signVariation (List.zipWith (fun e a => sign ((-1) ^ e * a)) degrees leading) : ℤ) -
      signVariation (leading.map sign)

private theorem map_zipWith_aligned {A B C D : Type*} (f : A → B) (g : A → C) (h : B → C → D)
    (xs : List A) : List.zipWith h (xs.map f) (xs.map g) = xs.map (fun x => h (f x) (g x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.zipWith_cons_cons, ih]

/-- For a nonzero first polynomial and a coprime second polynomial of lower degree or zero, subtract
the Sturm sign variation at positive infinity from the variation at negative infinity. -/
theorem determinantEndpointQuery_eq (sign : K → Option Bool) {p q : Polynomial K} (hp : p ≠ 0)
    (hdeg : q ≠ 0 → q.natDegree < p.natDegree) (hcop : IsCoprime p q) :
    determinantEndpointQuery sign p q =
      (signVariation ((sturmSeq p q).map fun f => sign ((-1) ^ f.natDegree * f.leadingCoeff)) : ℤ) -
        signVariation ((sturmSeq p q).map fun f => sign f.leadingCoeff) := by
  by_cases hq : q = 0
  · simp [determinantEndpointQuery, hq, sturmSeq_cons hp]
  · simp only [determinantEndpointQuery, ite_eq_right hq, sturmDegreeList_eq hp hq (hdeg hq) hcop,
      sturmReconstructedLeading_eq hp hq (hdeg hq) hcop, map_zipWith_aligned, List.map_map,
        Function.comp_def]

/-- The determinant query is valid at any specialization of algebraic
parameters into the reals, including irrational coefficient fields. -/
theorem determinantEndpointQuery_mod_realRootSum {p g : Polynomial ℝ}
    (hp : p.Separable) (hcop : IsCoprime p g) :
    determinantEndpointQuery evaluationSign p ((p.derivative * g) % p) =
      ∑ x ∈ p.roots.toFinset, if 0 < g.eval x then 1 else -1 := by
  have hinit : IsCoprime (-(p.derivative * g)) p :=
    (IsCoprime.neg_left_iff _ _).mpr (IsCoprime.mul_right hp hcop).symm
  have hc : IsCoprime p ((p.derivative * g) % p) := by
    simpa only [neg_neg] using isCoprime_sturm_step hinit
  have hdeg (hn : (p.derivative * g) % p ≠ 0) :
      ((p.derivative * g) % p).natDegree < p.natDegree :=
    natDegree_lt_natDegree hn (degree_mod_lt _ hp.ne_zero)
  rw [determinantEndpointQuery_eq evaluationSign hp.ne_zero hdeg hc]
  exact sturm_query hc hp.ne_zero (fun t ht => by
    simp only [EuclideanDomain.mod_eq_sub_mul_div, eval_sub, eval_mul, ht, zero_mul, sub_zero])

end PolynomialSystems
