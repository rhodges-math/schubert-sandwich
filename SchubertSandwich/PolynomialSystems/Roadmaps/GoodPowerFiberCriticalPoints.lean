import SchubertSandwich.PolynomialSystems.Roadmaps.DeformationCriticalPoints
import SchubertSandwich.PolynomialSystems.Roadmaps.FixedCoordinates

/-! # Critical points in fibers with good leading power forms -/

namespace PolynomialSystems

open Finset Matrix MvPolynomial

variable {K ι κ : Type*} [Field K] [Fintype ι] [Fintype κ]

omit [Fintype ι] [Fintype κ] in
private theorem totalDegree_sub_top_lt (p : MvPolynomial (ι ⊕ κ) K) {d : ℕ}
    (hd : 0 < d) (h : p.totalDegree ≤ d) :
    (p - homogeneousComponent d p).totalDegree < d := by
  classical
  rw [totalDegree, Finset.sup_lt_iff hd]
  intro e he
  by_contra! he'
  change d ≤ e.degree at he'
  have hzero : (p - homogeneousComponent d p).coeff e = 0 := by
    rcases eq_or_lt_of_le he' with heq | hlt
    · simp only [coeff_sub, coeff_homogeneousComponent, heq, ite_true, sub_self]
    · rw [coeff_sub, coeff_homogeneousComponent, ite_eq_right hlt.ne', sub_zero]
      exact coeff_eq_zero_of_totalDegree_lt (h.trans_lt hlt)
  exact (mem_support_iff.mp he) hzero

end PolynomialSystems
