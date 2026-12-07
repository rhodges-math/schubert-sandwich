
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Construction.GeneralSturmMask
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Arithmetic.LinearQuotient
import SchubertSandwich.AlgebraicAlgorithms.Neff.Contours.RationalContourSigns

/-! # Candidate roots from the determinant remainder chain -/

namespace PolynomialSystems

open Polynomial
open scoped Polynomial

variable {K : Type*} [Field K] [DecidableEq K]

/-- Read the roots of degree-one quotients in chain order. -/
noncomputable def rootsFromAdjacentRows : List K[X] → List K
  | a :: b :: tail => (determinantLinearQuotientRoot a b).toList ++ rootsFromAdjacentRows
    (b :: tail)
  | _ => []

omit [DecidableEq K] in
private theorem root_mem_of_adjacent_rows (left right : K[X]) (x : K)
    (hx : determinantLinearQuotientRoot left right = some x)
    (pre suffix : List K[X]) :
    x ∈ rootsFromAdjacentRows (pre ++ left :: right :: suffix) := by
  induction pre with
  | nil => simp [rootsFromAdjacentRows, hx]
  | cons first pre ih =>
    cases hh : pre ++ left :: right :: suffix with
    | nil => simp at hh
    | cons next rest =>
      simp only [List.cons_append, hh, rootsFromAdjacentRows, List.mem_append]
      exact Or.inr (hh ▸ ih)

/-- The horizontal-shift candidate list reads adjacent monic rows. -/
noncomputable def determinantLinearQuotientRoots (p q : K[X]) : List K :=
  if q = 0 ∨ ¬ q.natDegree < p.natDegree then [] else rootsFromAdjacentRows
    (sturmNormalizedRows p q)

/-- Every linear quotient root occurs in the list from the normalized remainder rows. -/
theorem mem_linearQuotientRoots_of_adjacent {p q a b : K[X]}
    {pre suffix : List K[X]} (hp : p ≠ 0) (hq : q ≠ 0) (hdeg : q.natDegree < p.natDegree)
    (hrows : sturmSeq p q = pre ++ a :: b :: suffix) (hdrop : a.natDegree = b.natDegree + 1)
    {x : K} (hx : (a / b).IsRoot x) :
    x ∈ determinantLinearQuotientRoots p q := by
  have ha : a ∈ sturmSeq p q := by simp [hrows]
  have hb : b ∈ sturmSeq p q := by simp [hrows]
  have hroot := (linearQuotientRoot_normalize_spec
    (ne_zero_of_mem_sturmSeq ha) (ne_zero_of_mem_sturmSeq hb) hdrop x).mpr hx
  rw [determinantLinearQuotientRoots, ite_eq_right (not_or.mpr ⟨hq, not_not.mpr hdeg⟩),
    sturmNormalizedRows_eq_general hp hq hdeg, hrows, List.map_append, List.map_cons, List.map_cons]
  exact root_mem_of_adjacent_rows _ _ _ hroot _ _


omit [DecidableEq K] in
private theorem determinantLinearQuotientRoot_map {L : Type*} [Field L] (f : K →+* L)
    {a b : K[X]} (ha : a ≠ 0) (hb : b ≠ 0) :
    determinantLinearQuotientRoot (a.map f) (b.map f) =
      (determinantLinearQuotientRoot a b).map f := by
  have hdeg (p : K[X]) : (p.map f).natDegree = p.natDegree := natDegree_map_eq_of_injective
    f.injective p
  by_cases h : a.natDegree = b.natDegree + 1
  · have h' : (a.map f).natDegree = (b.map f).natDegree + 1 := by simpa only [hdeg] using h
    rw [determinantLinearQuotientRoot_eq ha hb h,
      determinantLinearQuotientRoot_eq ((Polynomial.map_ne_zero_iff f.injective).mpr ha)
        ((Polynomial.map_ne_zero_iff f.injective).mpr hb) h', ← Polynomial.map_div]
    simp only [coeff_map, Option.map_some, map_div₀, map_neg]
  · have h' : ¬ (a.map f).natDegree = (b.map f).natDegree + 1 := by simpa only [hdeg] using h
    simp only [determinantLinearQuotientRoot, dite_eq_right h, dite_eq_right h', Option.map_none]

omit [DecidableEq K] in
private theorem rootsFromAdjacentRows_map {L : Type*} [Field L] (f : K →+* L)
    (rows : List K[X]) (hn : ∀ r ∈ rows, r ≠ 0) :
    rootsFromAdjacentRows (rows.map (Polynomial.map f)) =
      (rootsFromAdjacentRows rows).map f := by
  cases rows with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons b tail =>
      have ha : a ≠ 0 := hn a (by simp)
      have hb : b ≠ 0 := hn b (by simp)
      have htail := rootsFromAdjacentRows_map f (b :: tail)
        (fun r hr => hn r (List.mem_cons_of_mem _ hr))
      simp only [List.map_cons, rootsFromAdjacentRows, determinantLinearQuotientRoot_map f ha hb,
        List.map_append]
      rw [← List.map_cons, htail]
      congr 1
      cases determinantLinearQuotientRoot a b <;> rfl
termination_by rows.length

/-- Embedding the coefficient field preserves the complete finite list of quotient roots. -/
theorem determinantLinearQuotientRoots_map {L : Type*} [Field L] [DecidableEq L]
    (f : K →+* L) (p q : K[X]) :
    determinantLinearQuotientRoots (p.map f) (q.map f) =
      (determinantLinearQuotientRoots p q).map f := by
  have hdeg (r : K[X]) : (r.map f).natDegree = r.natDegree := natDegree_map_eq_of_injective
    f.injective r
  have he : q.map f = 0 ↔ q = 0 := Polynomial.map_eq_zero_iff f.injective
  unfold determinantLinearQuotientRoots
  simp only [he, hdeg]
  split_ifs with h
  · rfl
  · push Not at h
    obtain ⟨hq, hdeg'⟩ := h
    have hp : p ≠ 0 := fun h => by simp [h] at hdeg'
    have hdeg'' : (q.map f).natDegree < (p.map f).natDegree := by rwa [hdeg, hdeg]
    rw [sturmNormalizedRows_eq_general hp hq hdeg',
      sturmNormalizedRows_eq_general ((Polynomial.map_ne_zero_iff f.injective).mpr hp)
        ((Polynomial.map_ne_zero_iff f.injective).mpr hq) hdeg'', sturmSeq_map]
    have hmap : ((sturmSeq p q).map (Polynomial.map f)).map normalize =
        ((sturmSeq p q).map normalize).map (Polynomial.map f) := by
      simp only [List.map_map]
      apply List.map_congr_left
      intro r _
      exact (Polynomial.map_normalize r f).symm
    rw [hmap]
    exact rootsFromAdjacentRows_map f _ (fun r hr => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
      exact (monic_normalize (ne_zero_of_mem_sturmSeq hs)).ne_zero)

end PolynomialSystems
