import SchubertSandwich.SchubertIntersections.MonkPencilMembers
import SchubertSandwich.SchubertIntersections.MonkShortIncidences
import SchubertSandwich.SchubertIntersections.PluckerCoverSupport

/-! # The zero pencil member is the crossing-cover endpoint

Avoiding the short incidence images leaves only codimension-one cells on the
zero section. The Plücker restriction classifies these as exactly the crossing
covers, with longest reversal converting the second Schubert label to the
coefficient convention.
-/

namespace SchubertIntersections

open FlagVarieties Schubert.FinPermutation

private theorem pencil_rev_twice {n : ℕ} (a : Equiv.Perm (Fin n)) :
    (a.trans Fin.revPerm).trans Fin.revPerm = a := by
  ext i
  simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_rev]

/-- In the absence of short intersections, the zero common-pencil fiber is precisely the
union of the crossing-cover Schubert intersections in the second factor. -/
theorem monkPencilMember_zero {n : ℕ} (cut : Fin (n - 1))
    (u v w : Equiv.Perm (Fin n)) (hdegree : length w = length u + length v + 1)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hshort : matrixPairEntries (gh.1.val, gh.2.val) ∉ shortIncidenceParameterImages n) :
    monkPencilMember cut u v w gh 0 = monkSecondEndpoint cut u v w gh := by
  ext P
  constructor
  · rintro ⟨hInc, hPencil⟩
    let U := u.trans Fin.revPerm
    let V := v.trans Fin.revPerm
    have hdiv : inverseTranslateSecond n (P, gh) ∈ pluckerDivisor V cut :=
      (pluckerPencilSet_zero_transport V w cut gh.1⁻¹ (gh.2⁻¹).val P).mp hPencil
    obtain ⟨a, x, hau, hx⟩ := exists_cellFlag_eq_of_mem_schubertSet U hInc.1
    obtain ⟨b, y, hbv, hy⟩ := exists_cellFlag_eq_of_mem_schubertSet V hInc.2.1
    obtain ⟨c, z, hcw, hz⟩ := exists_cellFlag_eq_of_mem_schubertSet w hInc.2.2
    have hcell : (P, gh) ∈ openCellIncidence a b c := ⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩
    have hlarge : 2 * length (Fin.revPerm : Equiv.Perm (Fin n)) ≤
        length a + length b + length c := by
      by_contra hlt
      exact hshort (shortIntersection_entries_mem a b c (lt_of_not_ge hlt) gh P
        (openCellIncidence_subset_incidence a b c hcell))
    have hcoord : pluckerCoordinate V (pluckerCutColumns cut) (cellMatrix b y) = 0 := by
      apply (matrixFlag_mem_pluckerDivisor_iff V cut (cellMatrix b y)
        (cellMatrix_isUnit_det b y)).mp
      change cellFlag b y ∈ pluckerDivisor V cut
      rw [hy]
      exact hdiv
    have ha := length_le_of_strongBruhatLE hau
    have hb := length_le_of_strongBruhatLE hbv
    have hc := length_le_of_strongBruhatLE hcw
    have hstrict : length b < length V := by
      by_contra hnot
      have heq : b = V := eq_of_strongBruhatLE_of_length_eq hbv (by omega)
      subst b
      rw [pluckerCoordinate_cellMatrix] at hcoord
      exact one_ne_zero hcoord
    have hdim : length U + length V + length w =
        2 * length (Fin.revPerm : Equiv.Perm (Fin n)) + 1 :=
      monkPencil_dimension u v w hdegree
    have hcoverlen : length V = length b + 1 := by omega
    have hcover := monkCover_of_plucker_zero b V cut hbv hcoverlen y hcoord
    have hcoefficient : MonkCover cut v (b.trans Fin.revPerm) := by
      simpa only [V, pencil_rev_twice] using hcover.reverse
    apply Set.mem_iUnion.mpr
    refine ⟨⟨b.trans Fin.revPerm, hcoefficient⟩, ?_⟩
    change P ∈ schubertIntersectionSet U ((b.trans Fin.revPerm).trans Fin.revPerm) w gh
    rw [pencil_rev_twice]
    refine ⟨hInc.1, ?_, hInc.2.2⟩
    rw [← hy]
    exact cellFlag_mem_schubertSet b y
  · intro hEndpoint
    obtain ⟨k, hP⟩ := Set.mem_iUnion.mp hEndpoint
    have hb := balanced_schubertCell_lengths u k.val w (monkSecond_balanced hdegree k.prop)
    have hopen := balancedIntersection_mem_open gh hshort
      (u.trans Fin.revPerm) (k.val.trans Fin.revPerm) w hb P hP
    obtain ⟨y, hy⟩ := hopen.2.1
    have hcover : MonkCover cut (k.val.trans Fin.revPerm) (v.trans Fin.revPerm) := k.prop.reverse
    have hsecond : inverseTranslateSecond n (P, gh) ∈ schubertSet (v.trans Fin.revPerm) := by
      rw [← hy]
      exact cellFlag_mem_schubert_of_monkCover hcover y
    refine ⟨⟨hP.1, hsecond, hP.2.2⟩, ?_⟩
    apply (pluckerPencilSet_zero_transport (v.trans Fin.revPerm) w cut gh.1⁻¹
      (gh.2⁻¹).val P).mpr
    change inverseTranslateSecond n (P, gh) ∈ pluckerDivisor (v.trans Fin.revPerm) cut
    rw [← hy]
    exact (matrixFlag_mem_pluckerDivisor_iff _ cut _ (cellMatrix_isUnit_det _ y)).mpr
      (pluckerCoordinate_zero_of_monkCover hcover y)

end SchubertIntersections
