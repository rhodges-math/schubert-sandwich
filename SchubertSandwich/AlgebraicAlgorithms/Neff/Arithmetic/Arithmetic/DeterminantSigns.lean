
import SchubertSandwich.AlgebraicAlgorithms.Neff.Roots.SturmLeadingSigns
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.GeneralSturmMask
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Arithmetic.DetSquarefreePart
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedSturmVariation

/-! # Recovering signed variation from the determinant rows -/

namespace PolynomialSystems

open Polynomial Finset
open scoped Polynomial BigOperators

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Recover a Sturm row's leading coefficient from its parity subsequence of Euclidean remainder
coefficients. -/
noncomputable def determinantSturmLeadingCoeff (p q : K[X])
    (rows : List K[X]) (i : ℕ) : K :=
  let parity := i % 2
  let base := if parity = 0 then p.leadingCoeff else q.leadingCoeff
  base * ∏ j ∈ range (i / 2),
    let k := parity + 2 * j
    let a := -rows.getD k 0
    let b := rows.getD (k + 1) 0
    (a - determinantPolynomialQuotient a b * b).leadingCoeff

/-- Read the sign list from Cramer's monic rows and two independent products
of their leading-coefficient corrections. -/
noncomputable def determinantSturmSignList (p q : K[X]) (x : K) : List (Option Bool) :=
  let rows := sturmNormalizedRows p q
  (List.range rows.length).map fun i =>
    orderedEvaluationSign (determinantSturmLeadingCoeff p q rows i * (rows.getD i 0).eval x)

private theorem determinantSturmLeadingCoeff_eq {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (hdeg : q.natDegree < p.natDegree) {i : ℕ} (hi : i < (sturmSeq p q).length) :
    determinantSturmLeadingCoeff p q (sturmNormalizedRows p q) i =
      ((sturmSeq p q).getD i 0).leadingCoeff := by
  let chain := sturmSeq p q
  change i < chain.length at hi
  let rows := sturmNormalizedRows p q
  let row := fun j : ℕ => chain.getD j 0
  let lead := fun j : ℕ => (row j).leadingCoeff
  let ratios := fun j : ℕ =>
    let a := -rows.getD j 0
    let b := rows.getD (j + 1) 0
    (a - determinantPolynomialQuotient a b * b).leadingCoeff
  have hn := sturmNormalizedRows_eq_general hp hq hdeg
  have hrow (j : ℕ) (hj : j < chain.length) : row j = chain[j] := by
    simp only [row, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  have hnormalize (j : ℕ) (hj : j < chain.length) : rows.getD j 0 = normalize (row j) := by
    simp only [rows, hn, ← show chain = sturmSeq p q from rfl, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some, hrow j hj]
  have hstep (j : ℕ) (hj : j + 2 ≤ i) : lead (j + 2) = lead j * ratios j := by
    have hj₀ : j < chain.length := by omega
    have hj₁ : j + 1 < chain.length := by omega
    have hj₂ : j + 2 < chain.length := by omega
    have hsplit : chain =
        chain.take j ++ row j :: row (j + 1) :: row (j + 2) :: chain.drop (j + 3) := by
      calc
        _ = chain.take j ++ chain.drop j := (List.take_append_drop _ _).symm
        _ = _ := by
          rw [List.drop_eq_getElem_cons hj₀, List.drop_eq_getElem_cons hj₁,
            List.drop_eq_getElem_cons hj₂, hrow _ hj₀, hrow _ hj₁, hrow _ hj₂]
    have hnorm := sturmTriple_leadingCoeff_normalize hsplit
    have ha : row j ≠ 0 := by
      rw [hrow _ hj₀]
      exact ne_zero_of_mem_sturmSeq (List.getElem_mem hj₀)
    have hb : row (j + 1) ≠ 0 := by
      rw [hrow _ hj₁]
      exact ne_zero_of_mem_sturmSeq (List.getElem_mem hj₁)
    have hdegrees : (row (j + 1)).natDegree < (row j).natDegree := by
      have hchain := sturmSeq_pairwise_degree p q (fun _ => hdeg)
      rw [hrow _ hj₀, hrow _ hj₁]
      exact hchain.rel_get_of_lt (a := ⟨j, hj₀⟩) (b := ⟨j + 1, hj₁⟩) (by simp)
    change (row (j + 2)).leadingCoeff = (row j).leadingCoeff *
      ((-rows.getD j 0) - determinantPolynomialQuotient (-rows.getD j 0) (rows.getD (j + 1) 0) *
        rows.getD (j + 1) 0).leadingCoeff
    rw [hnormalize _ hj₀, hnormalize _ hj₁, determinantPolynomialQuotient_eq
      (neg_ne_zero.mpr (monic_normalize ha).ne_zero) (monic_normalize hb).ne_zero]
    · rw [mul_comm ((-normalize (row j)) / normalize (row (j + 1))),
      ← EuclideanDomain.mod_eq_sub_mul_div]
      exact hnorm
    · simp [hdegrees.le]
  let parity := i % 2
  have hi' : parity + 2 * (i / 2) = i := by dsimp [parity]; omega
  have hbase : lead parity = if parity = 0 then p.leadingCoeff else q.leadingCoeff := by
    have hsmall : parity = 0 ∨ parity = 1 := by dsimp [parity]; omega
    rcases hsmall with h | h
    · simp only [lead, row, h, ite_true]
      change ((sturmSeq p q).getD 0 0).leadingCoeff = _
      rw [sturmSeq_cons hp, List.getD_cons_zero]
    · simp only [lead, row, h, Nat.one_ne_zero, ite_false]
      change ((sturmSeq p q).getD 1 0).leadingCoeff = _
      rw [sturmSeq_cons hp, sturmSeq_cons hq]
      rfl
  have hprod := twoStepMultipliers_product lead ratios parity (i / 2)
    (fun j hj => hstep j (hi' ▸ hj))
  rw [hi', hbase] at hprod
  exact hprod.symm

/-- Determinant recovery supplies the same sign list as the signed
Euclidean remainder sequence. -/
theorem determinantSturmSignList_eq {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0)
    (hdeg : q.natDegree < p.natDegree) (x : K) :
    determinantSturmSignList p q x = orderedSturmSignList p q x := by
  let chain := sturmSeq p q
  let rows := sturmNormalizedRows p q
  have hrows : rows = chain.map normalize := sturmNormalizedRows_eq_general hp hq hdeg
  unfold determinantSturmSignList orderedSturmSignList
  change (List.range rows.length).map _ = chain.map _
  apply List.ext_getElem
  · simp only [List.length_map, List.length_range, hrows]
  · intro i hi hl
    have hic : i < chain.length := by simpa only [List.length_map] using hl
    have hir : i < rows.length := by simpa only [hrows, List.length_map] using hic
    have heq : chain[i] ≠ 0 := ne_zero_of_mem_sturmSeq (List.getElem_mem hic)
    simp only [List.getElem_map, List.getElem_range]
    rw [determinantSturmLeadingCoeff_eq hp hq hdeg hic]
    have heq' : chain.getD i 0 = chain[i] := by simp [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hic]
    have hrow : rows.getD i 0 = normalize chain[i] := by
      simp [hrows, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hic]
    rw [heq', hrow]
    congr 1
    have he := congrArg (Polynomial.eval x) (polynomial_eq_leadingCoeff_mul_normalize heq)
    simpa only [eval_mul, eval_C] using he.symm


/-- Arbitrary initial degrees reduce to one strict-decreasing tail, after at
most the first remainder. -/
noncomputable def determinantSturmSignListInitial (p q : K[X]) (x : K) : List (Option Bool) :=
  if p = 0 then [] else
    if q = 0 then [orderedEvaluationSign (p.eval x)] else
      let r := determinantPolynomialRemainder (-p) q
      orderedEvaluationSign (p.eval x) ::
        if r = 0 then [orderedEvaluationSign (q.eval x)] else determinantSturmSignList q r x

/-- The special first step preserves the signs for equal initial degrees and
for the two zero cases. -/
theorem determinantSturmSignListInitial_eq (p q : K[X]) (x : K) :
    determinantSturmSignListInitial p q x = orderedSturmSignList p q x := by
  unfold determinantSturmSignListInitial orderedSturmSignList
  split_ifs with hp hq
  · simp [hp]
  · simp [hq, hp]
  · rw [determinantPolynomialRemainder_eq, sturmSeq_cons hp, List.map_cons]
    dsimp only
    by_cases hr : (-p) % q = 0
    · simp [hr, hq]
    · rw [ite_eq_right hr]
      have hdeg := natDegree_lt_natDegree hr (degree_mod_lt (-p) hq)
      exact congrArg (orderedEvaluationSign (p.eval x) :: ·)
        (determinantSturmSignList_eq hq hr hdeg x)

end PolynomialSystems
