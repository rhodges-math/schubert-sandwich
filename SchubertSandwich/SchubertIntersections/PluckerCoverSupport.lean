import SchubertSandwich.SchubertIntersections.PluckerRestrictions
import SchubertSandwich.SchubertIntersections.MonkBruhat
import SchubertSandwich.SchubertIntersections.PluckerBoundaryCells
import SchubertSandwich.FlagVarieties.TypeA.Permutations.BruhatCodimensionOne

/-! # The crossing-cover support of a Plücker divisor

In codimension one every lower Bruhat label is obtained by a transposition.
The selected minor vanishes exactly when that transposition crosses the cut.
Its transverse coefficient on each such component is one.
-/

namespace SchubertIntersections

open FlagVarieties Matrix Schubert.FinPermutation

/-- Vanishing on a codimension-one cell forces the corresponding transposition to cross the cut. -/
theorem monkCover_of_plucker_zero {K : Type*} [Field K] {n : ℕ}
    (y w : Equiv.Perm (Fin n)) (cut : Fin (n - 1)) (hyw : y ≤ᴮ w)
    (hlen : length w = length y + 1) (x : CellIndex y → K)
    (hzero : pluckerCoordinate w (pluckerCutColumns cut) (cellMatrix y x) = 0) :
    MonkCover cut y w := by
  obtain ⟨p, q, hpq, hw⟩ := exists_swap_of_bruhat_cover hyw hlen
  have hp : p.val ≤ cut.val := by
    by_contra hnot
    have hcp : cut.val < p.val := lt_of_not_ge hnot
    have hcq : cut.val < q.val := hcp.trans hpq
    have hone := pluckerCutCoordinate_swap_outside y cut p q hcp hcq x
    rw [hw, hone] at hzero
    exact one_ne_zero hzero
  have hq : cut.val < q.val := by
    by_contra hnot
    have hqc : q.val ≤ cut.val := le_of_not_gt hnot
    have hone := pluckerCutCoordinate_swap_inside y cut p q hpq.ne hp hqc x
    rw [hw, hone] at hzero
    exact (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)) hzero
  refine ⟨(p, q), ⟨hpq, hp, hq, ?_⟩, hw⟩
  rw [← hw]
  exact hlen

/-- The crossing cover's whole affine boundary cell lies on the selected Plücker divisor. -/
theorem pluckerCoordinate_zero_of_monkCover {K : Type*} [Field K] {n : ℕ}
    {y w : Equiv.Perm (Fin n)} {cut : Fin (n - 1)} (h : MonkCover cut y w)
    (x : CellIndex y → K) :
    pluckerCoordinate w (pluckerCutColumns cut) (cellMatrix y x) = 0 := by
  obtain ⟨⟨p, q⟩, hstep, rfl⟩ := h
  simpa only [pluckerBoundaryFrame, Matrix.transvection_zero, mul_one] using
    pluckerCutCoordinate_boundary y cut p q hstep.2.1 hstep.2.2.1 hstep.values_lt x (0 : K)

/-- Every affine cell of a crossing predecessor lies in the corresponding Schubert closure. -/
theorem cellFlag_mem_schubert_of_monkCover {n : ℕ}
    {y w : Equiv.Perm (Fin n)} {cut : Fin (n - 1)} (h : MonkCover cut y w)
    (x : CellIndex y → ℂ) : cellFlag y x ∈ schubertSet w := by
  obtain ⟨⟨p, q⟩, hstep, rfl⟩ := h
  rw [← pluckerBoundaryFlag_zero y p q hstep.1 x]
  exact pluckerBoundaryFlag_mem_schubertSet y p q hstep.1 hstep.values_lt x 0

/-- Among codimension-one boundary cells, the selected divisor is supported
exactly on crossing covers. -/
theorem pluckerCutCoordinate_cover_zero_iff {K : Type*} [Field K] {n : ℕ}
    (y w : Equiv.Perm (Fin n)) (cut : Fin (n - 1)) (hyw : y ≤ᴮ w)
    (hlen : length w = length y + 1) (x : CellIndex y → K) :
    pluckerCoordinate w (pluckerCutColumns cut) (cellMatrix y x) = 0 ↔ MonkCover cut y w :=
  ⟨monkCover_of_plucker_zero y w cut hyw hlen x,
    fun h => pluckerCoordinate_zero_of_monkCover h x⟩

end SchubertIntersections
