import SchubertSandwich.AlgebraicAlgorithms.Sturm.Projection.DegreeMask
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Remainder.Signs
import Mathlib.Data.List.GetD

/-! # Computing signed leading coefficients from parallel monic rows -/

namespace PolynomialSystems

open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K] [DecidableEq K]

private noncomputable def localLeadingMultiplier (rows : List (Polynomial K)) (i : ℕ) : K :=
  ((-(rows.getD i 0)) % rows.getD (i + 1) 0).leadingCoeff

private theorem normalizedRowAt_eq (rows : List (Polynomial K)) (i : ℕ) :
    (rows.map normalize).getD i 0 = normalize (rows.getD i 0) := by
  simpa only [normalize_zero] using rows.getD_map (0 : Polynomial K) normalize (n := i)

private theorem sturmLeadingCoeff_twoStep (p q : Polynomial K) (i : ℕ)
    (hi : i + 2 < (sturmSeq p q).length) :
    ((sturmSeq p q).getD (i + 2) 0).leadingCoeff =
      ((sturmSeq p q).getD i 0).leadingCoeff *
        localLeadingMultiplier ((sturmSeq p q).map normalize) i := by
  let l := sturmSeq p q
  have h2 : i + 2 < l.length := hi
  have h0 : i < l.length := by omega
  have h1 : i + 1 < l.length := by omega
  have hsplit : l = l.take i ++ (l[i] :: l[i + 1] :: l[i + 2] :: l.drop (i + 3)) := by
    have he := (l.take_append_drop i).symm
    rw [List.drop_eq_getElem_cons h0, List.drop_eq_getElem_cons h1,
      List.drop_eq_getElem_cons h2] at he
    exact he
  have h := sturmSeq_triple_leadingCoeff_normalize (l.take i) (l.drop (i + 3))
    l[i] l[i + 1] l[i + 2] hsplit
  change (l.getD (i + 2) 0).leadingCoeff =
    (l.getD i 0).leadingCoeff * localLeadingMultiplier (l.map normalize) i
  simpa only [localLeadingMultiplier, normalizedRowAt_eq, List.getD_eq_getElem _ _ h0,
    List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] using h

/-- Evaluate two independent parity prefix products of local monic remainder factors. -/
noncomputable def sturmReconstructedLeading (p q : Polynomial K) : List K :=
  let rows := sturmNormalizedRows p q
  List.ofFn fun i : Fin rows.length =>
    let parity := i.val % 2
    let initial := if parity = 0 then p.leadingCoeff else q.leadingCoeff
    initial * ∏ k ∈ Finset.range (i.val / 2), localLeadingMultiplier rows (2 * k + parity)

/-- The parallel prefix products recover the signed leading coefficients in chain order. -/
theorem sturmReconstructedLeading_eq {p q : Polynomial K} (hp : p ≠ 0) (hq : q ≠ 0)
    (hdeg : q.natDegree < p.natDegree) (hcop : IsCoprime p q) :
    sturmReconstructedLeading p q = (sturmSeq p q).map leadingCoeff := by
  rw [sturmReconstructedLeading, sturmNormalizedRows_eq hp hq hdeg hcop]
  let l := sturmSeq p q
  let value := fun k => (l.getD k 0).leadingCoeff
  let factor := localLeadingMultiplier (l.map normalize)
  have hprefix (i : ℕ) (hi : i < l.length) :
      value i = (if i % 2 = 0 then p.leadingCoeff else q.leadingCoeff) *
        ∏ k ∈ Finset.range (i / 2), factor (2 * k + i % 2) := by
    have hbit : i % 2 = 0 ∨ i % 2 = 1 := by omega
    have hinit : value (i % 2) = if i % 2 = 0 then p.leadingCoeff else q.leadingCoeff := by
      rcases hbit with h | h
      · simp [h, value, l, sturmSeq_cons hp]
      · simp [h, value, l, sturmSeq_cons hp, sturmSeq_cons hq]
    have hsplit : 2 * (i / 2) + i % 2 = i := by omega
    have h := twoStep_mul_eq_prefixProduct value factor
      (length := l.length) (sturmLeadingCoeff_twoStep p q) (i % 2) (i / 2) (by rwa [hsplit])
    rwa [hsplit, hinit] at h
  apply List.ext_getElem (by simp)
  intro i hi hj
  have h : i < l.length := by simpa [l] using hj
  simp only [List.getElem_ofFn, List.getElem_map]
  refine (hprefix i h).symm.trans ?_
  change (l.getD i 0).leadingCoeff = l[i].leadingCoeff
  rw [List.getD_eq_getElem _ _ h]

end PolynomialSystems
