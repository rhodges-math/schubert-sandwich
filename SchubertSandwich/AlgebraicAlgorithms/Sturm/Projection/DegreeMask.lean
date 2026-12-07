import SchubertSandwich.AlgebraicAlgorithms.Algebra.Remainder.Matrix
import Mathlib.Data.List.Sort

/-! # Degree flags and normalized rows for the signed remainder sequence -/

namespace PolynomialSystems

open Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- The initial degree is present. Below it, each candidate is tested by a
separate truncated Sylvester determinant. -/
noncomputable def sturmDegreeMask (p q : Polynomial K) (j : ℕ) : Bool :=
  if j = p.natDegree then true else
    if j ≤ q.natDegree then decide ((remainderSylvesterMatrix p q j).det ≠ 0) else false

/-- A degree flag is true exactly at a signed remainder degree. -/
theorem sturmDegreeMask_spec {p q : Polynomial K} (hp : p ≠ 0) (hq : q ≠ 0)
    (hdeg : q.natDegree < p.natDegree) (hcop : IsCoprime p q) (j : ℕ) :
    sturmDegreeMask p q j = true ↔ ∃ r ∈ sturmSeq p q, r.natDegree = j := by
  by_cases h : j = p.natDegree
  · simp only [sturmDegreeMask, ite_eq_left h, true_iff]
    exact ⟨p, mem_sturmSeq_self hp, h.symm⟩
  by_cases hj : j ≤ q.natDegree
  · simp only [sturmDegreeMask, ite_eq_right h, ite_eq_left hj, decide_eq_true_eq]
    exact coprimeDet_ne_zero_iff_sturmDegree hq hdeg hcop hj
  · simp only [sturmDegreeMask, ite_eq_right h, ite_eq_right hj, Bool.false_eq_true, false_iff]
    rintro ⟨r, hr, rfl⟩
    exact (sturmSeq_degree_eq_or_le hp hq hr).elim h hj

/-- Read all selected degree flags in descending order. -/
noncomputable def sturmDegreeList (p q : Polynomial K) : List ℕ :=
  (List.range (p.natDegree + 1)).reverse.filter (sturmDegreeMask p q)

/-- The flagged degrees in descending order are precisely the chain's degree sequence. -/
theorem sturmDegreeList_eq {p q : Polynomial K} (hp : p ≠ 0) (hq : q ≠ 0)
    (hdeg : q.natDegree < p.natDegree) (hcop : IsCoprime p q) :
    sturmDegreeList p q = (sturmSeq p q).map Polynomial.natDegree := by
  have hmask : (sturmDegreeList p q).SortedGT :=
    ((List.sortedLT_range (p.natDegree + 1)).reverse.pairwise.filter _).sortedGT
  have hchain : ((sturmSeq p q).map Polynomial.natDegree).SortedGT :=
    (List.pairwise_map.mpr (sturmSeq_pairwise_degree p q fun _ => hdeg)).sortedGT
  apply hmask.eq_of_mem_iff hchain
  intro j
  simp only [sturmDegreeList, List.mem_filter, List.mem_reverse, List.mem_range, List.mem_map,
    sturmDegreeMask_spec hp hq hdeg hcop]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  obtain ⟨r, hr, rfl⟩ := h
  rcases sturmSeq_degree_eq_or_le hp hq hr with he | he <;> omega

/-- Read the monic rows by their flagged degrees. -/
noncomputable def sturmNormalizedRows (p q : Polynomial K) : List (Polynomial K) :=
  (sturmDegreeList p q).map fun j =>
    if j = p.natDegree then normalize p else remainderMonicPolynomial p q j

/-- The determinant and Cramer computations return the monic normalized chain. -/
theorem sturmNormalizedRows_eq {p q : Polynomial K} (hp : p ≠ 0) (hq : q ≠ 0)
    (hdeg : q.natDegree < p.natDegree) (hcop : IsCoprime p q) :
    sturmNormalizedRows p q = (sturmSeq p q).map normalize := by
  rw [sturmNormalizedRows, sturmDegreeList_eq hp hq hdeg hcop, List.map_map]
  apply List.map_congr_left
  intro r hr
  by_cases h : r.natDegree = p.natDegree
  · simp only [Function.comp_apply, ite_eq_left h]
    rw [sturmSeq_eq_head_of_degree_eq hp hq hdeg hr h]
  · have hj := (sturmSeq_degree_eq_or_le hp hq hr).resolve_left h
    simp only [Function.comp_apply, ite_eq_right h]
    exact remainderMonicPolynomial_eq_normalize hq hdeg hcop hr hj

end PolynomialSystems
