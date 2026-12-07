import SchubertSandwich.FlagVarieties.Schubert.BorelFlat
import SchubertSandwich.FlagVarieties.TypeA.Permutations.BruhatCodimensionOne
import SchubertSandwich.SchubertIntersections.MonkBruhat
import SchubertSandwich.SchubertIntersections.PluckerBoundaryCells
import SchubertSandwich.SchubertIntersections.PluckerPencilPoint

/-! # Schubert support at complex points of a pencil fiber -/

noncomputable section

namespace SchubertIntersections.AlgebraicIncidence

open AlgebraicGeometry FlagVarieties
open Schubert.FinPermutation

/-- The Schubert support over the polynomial base imposes the same rank bounds at
complex points as the support over the complex base. -/
theorem pencilFlagPoint_bruhatLE {n : ℕ} (t : ℂ) (v w : Equiv.Perm (Fin n))
    (x : CellIndex v → ℂ)
    (h : pencilFlagPoint t (cellFlag v x) (IsLocalRing.closedPoint ℂ) ∈
      (schubertVariety (Polynomial ℂ) n w).support) :
    v ≤ᴮ w := by
  let R := Polynomial ℂ
  let : Algebra R ℂ := (Polynomial.evalRingHom t).toAlgebra
  have : Module.Flat R (BorelCoord R n) := borelCoord_flat R n
  let g := Matrix.GeneralLinearGroup.mk'' (cellMatrix v x) (cellMatrix_isUnit_det v x)
  let I := schubertVariety R n w
  obtain ⟨a, ha⟩ := pencilFlagPoint_lift t (cellFlag v x) I h
  intro p q
  by_contra hle
  have ht : bruhatRank w p q + 1 ≤ bruhatRank v p q :=
    Nat.succ_le_of_lt (lt_of_not_ge hle)
  obtain ⟨k, l, hk, hl, hdet⟩ := exists_cellMatrix_southwest_minor v x p q ht
  have hmem : coordinateMinor R n k l ∈ preimageIdeal R n I := by
    change coordinateMinor R n k l ∈ preimageIdeal R n (schubertVariety R n w)
    rw [preimageIdeal_schubertVariety]
    exact coordinateMinor_mem_schubertOrbitIdeal R w hk hl
  have hz := glPoint_eval_eq_zero_of_factor I g a ha hmem
  rw [coordinateMinor_eval] at hz
  change ((cellMatrix v x).submatrix k l).det = 0 at hz
  exact one_ne_zero (hdet.symm.trans hz)

/-- A cell with Bruhat label at most one step below the ambient label lies on the
Schubert support over any coefficient ring with complex evaluation. -/
theorem cellPoint_mem_schubert_short {R : Type} [CommRing R] [Algebra R ℂ]
    {n : ℕ} {v w : Equiv.Perm (Fin n)} (h : v ≤ᴮ w) (hlen : length w ≤ length v + 1)
    (x : CellIndex v → ℂ) :
    FlagScheme.ofRingFlag R (cellFlag v x) (IsLocalRing.closedPoint ℂ) ∈
      (schubertVariety R n w).support := by
  by_cases he : length v = length w
  · rw [← eq_of_strongBruhatLE_of_length_eq h he]
    exact cellFlag_point_mem_schubert (R := R) v x
  have hlength := length_le_of_strongBruhatLE h
  have hcover : length w = length v + 1 := by omega
  obtain ⟨p, q, hpq, hw⟩ := exists_swap_of_bruhat_cover h hcover
  have hvalues : v p < v q := by
    by_contra hnot
    have hle := length_le_of_strongBruhatLE (monkSwap_bruhatLE_of_descent v p q hpq
      (le_of_not_gt hnot))
    rw [← hw] at hle
    omega
  rw [hw, ← pluckerBoundaryFlag_zero v p q hpq x]
  exact pluckerBoundaryPoint_mem_schubert (R := R) v p q hpq hvalues x 0

end SchubertIntersections.AlgebraicIncidence
