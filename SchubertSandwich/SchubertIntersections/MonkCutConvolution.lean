import SchubertSandwich.SchubertIntersections.CutConvolutionDegrees
import SchubertSandwich.SchubertIntersections.MonkPencilParameters
import SchubertSandwich.SchubertIntersections.MonkPencilZero
import SchubertSandwich.SchubertIntersections.PencilEndpointCardinality
import SchubertSandwich.SchubertIntersections.PluckerPencilRegularity

/-! # Cut convolution for the generic Schubert counts -/

namespace SchubertIntersections

open FlagVarieties Schubert.FinPermutation Topology
open scoped BigOperators

private abbrev cutProjection {n : ℕ} (cut : Fin (n - 1)) (u v w : Equiv.Perm (Fin n))
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :=
  pluckerPencilProjection (v.trans Fin.revPerm) w cut (gh.1⁻¹).val (gh.2⁻¹).val
    (schubertIntersectionSet (u.trans Fin.revPerm) (v.trans Fin.revPerm) w gh)

private theorem cutProjection_proper {n : ℕ} (cut : Fin (n - 1)) (u v w : Equiv.Perm (Fin n))
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    IsProperMap (cutProjection cut u v w gh) := by
  apply isProperMap_pluckerPencilProjection
  exact (isClosed_threeFlagIncidence (isClosed_schubertSet _) (isClosed_schubertSet _)
    (isClosed_schubertSet _)).preimage (continuous_id.prodMk continuous_const)

private theorem card_cutProjection_fiber {n : ℕ} (cut : Fin (n - 1))
    (u v w : Equiv.Perm (Fin n))
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) (t : ℂ) :
    Nat.card (cutProjection cut u v w gh ⁻¹' {t}) =
      Nat.card (monkPencilMember cut u v w gh t) :=
  card_pluckerPencil_fiber _ _ _ _ _ _ _

private theorem cutConvolution_balanced {n : ℕ}
    (cut : Fin (n - 1)) (u v w : Equiv.Perm (Fin n))
    (hdegree : length w = length u + length v + 1) :
    (∑ y : Equiv.Perm (Fin n), if MonkCover cut v y then schubertCoefficient u y w else 0) =
      ∑ z : Equiv.Perm (Fin n), if MonkCover cut z w then schubertCoefficient u v z else 0 := by
  obtain ⟨gh, hgood, hgoodRev, hshort⟩ := exists_monkPencilParameters u v w hdegree
  let v' := w.trans Fin.revPerm
  let w' := v.trans Fin.revPerm
  let gh' := (gh.2, gh.1)
  have hdegree' : length w' = length u + length v' + 1 := monkPencil_reverse_degree hdegree
  have hshort' : matrixPairEntries (gh'.1.val, gh'.2.val) ∉ shortIncidenceParameterImages n :=
    shortIncidence_swap_not_mem gh.1.val gh.2.val hshort
  let p := cutProjection cut u v w gh
  let q := cutProjection cut u v' w' gh'
  obtain ⟨badP, hP, hP₀, hPlocal⟩ :=
    monkPencilProjection_regular cut u v w hdegree gh hshort (hgood cut)
  obtain ⟨badQ, hQ, hQ₀, hQlocal⟩ :=
    monkPencilProjection_regular cut u v' w' hdegree' gh' hshort' (hgoodRev cut)
  have hrecip (t : ℂ) (ht : t ≠ 0) : Nat.card (p ⁻¹' {t}) = Nat.card (q ⁻¹' {t⁻¹}) := by
    change Nat.card (cutProjection cut u v w gh ⁻¹' {t}) =
      Nat.card (cutProjection cut u v' w' gh' ⁻¹' {t⁻¹})
    rw [card_cutProjection_fiber, card_cutProjection_fiber,
      monkPencilMember_reverse cut u v w gh ht]
  have hcard := reciprocal_pencil_endpoint_card p q
    (cutProjection_proper cut u v w gh) (cutProjection_proper cut u v' w' gh')
    hP hQ hP₀ hQ₀ hPlocal hQlocal hrecip
  change Nat.card (cutProjection cut u v w gh ⁻¹' {(0 : ℂ)}) =
    Nat.card (cutProjection cut u v' w' gh' ⁻¹' {(0 : ℂ)}) at hcard
  rw [card_cutProjection_fiber, card_cutProjection_fiber,
    monkPencilMember_zero cut u v w hdegree gh hshort,
    monkPencilMember_zero cut u v' w' hdegree' gh' hshort'] at hcard
  rw [show monkSecondEndpoint cut u v' w' gh' = monkThirdEndpoint cut u v w gh from
    monkSecondEndpoint_reverse cut u v w gh] at hcard
  exact (monkSecondEndpoint_count (hgood cut)).2.symm.trans
    (hcard.trans (monkThirdEndpoint_count (hgood cut)).2)

/-- Convolving the generic Schubert counts with crossing covers in the second index
equals convolving with the corresponding predecessors in the third index. -/
theorem schubertCoefficient_cutConvolution {n : ℕ}
    (cut : Fin (n - 1)) (u v w : Equiv.Perm (Fin n)) :
    (∑ y : Equiv.Perm (Fin n), if MonkCover cut v y then schubertCoefficient u y w else 0) =
      ∑ z : Equiv.Perm (Fin n), if MonkCover cut z w then schubertCoefficient u v z else 0 := by
  by_cases hdegree : length w = length u + length v + 1
  · exact cutConvolution_balanced cut u v w hdegree
  · obtain ⟨hleft, hright⟩ := cutConvolution_zero_of_degree cut u v w hdegree
    exact hleft.trans hright.symm

end SchubertIntersections
