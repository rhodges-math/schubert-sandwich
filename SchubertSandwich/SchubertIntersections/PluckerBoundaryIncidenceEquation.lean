import SchubertSandwich.SchubertIntersections.PluckerBoundaryIncidenceTopology
import SchubertSandwich.SchubertIntersections.PluckerPencilLocus
import SchubertSandwich.FlagVarieties.Schubert.BorelAbsorption

/-! # The scalar equation in an open boundary incidence chart -/

noncomputable section

namespace SchubertIntersections

open FlagVarieties
open Schubert.FinPermutation (MonkStep)

/-- In the transverse boundary chart the pencil equation is the cleared polynomial. -/
theorem boundaryIncidencePoint_pencil_iff {n : ℕ}
    (u y w a b : Equiv.Perm (Fin n)) (cut : Fin (n - 1)) (p q : Fin n)
    (hs : MonkStep cut y (p, q)) (d : CellIncidenceCoordinates u y w × ℂ) (t : ℂ) :
    let x := (boundaryIncidenceSchubertPoint u y w cut p q hs d).val
    x.1 ∈ pluckerPencilSet a b cut (x.2.1⁻¹).val (x.2.2⁻¹).val t ↔
      affineBoundaryClearedPencil u y w a b cut p q
        (cellIncidenceAffineCoordinates d.1) d.2 t = 0 := by
  let F₁ := cellFrame u d.1.first
  let F₂ := Matrix.GeneralLinearGroup.mk'' (pluckerBoundaryFrame y p q d.1.second d.2)
    (pluckerBoundaryFrame_isUnit_det y p q hs.1 d.1.second d.2)
  let F₃ := cellFrame w d.1.third
  let B₂ := d.1.secondBorel
  let B₃ := d.1.thirdBorel
  change matrixFlag F₁.val ((Matrix.isUnit_iff_isUnit_det _).mp F₁.isUnit) ∈
      pluckerPencilSet a b cut ((F₁ * B₂.val * F₂⁻¹)⁻¹).val
        ((F₁ * B₃.val * F₃⁻¹)⁻¹).val t ↔ _
  rw [matrixFlag_mem_pluckerPencilSet_iff]
  have h₁ (i : Fin (cut.val + 1)) :
      B₂.val.val (pluckerCutColumns cut i) (pluckerCutColumns cut i) ≠ 0 :=
    upperUnits_diag_ne_zero B₂ _
  have h₂ (i : Fin (cut.val + 1)) :
      B₃.val.val (pluckerCutColumns cut i) (pluckerCutColumns cut i) ≠ 0 :=
    upperUnits_diag_ne_zero B₃ _
  have hp :
      (∏ i : Fin (cut.val + 1), B₂.val.val (pluckerCutColumns cut i) (pluckerCutColumns cut i)) *
        (∏ i : Fin (cut.val + 1), B₃.val.val (pluckerCutColumns cut i) (pluckerCutColumns cut i)) ≠
        0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => h₁ i)
      (Finset.prod_ne_zero_iff.mpr fun i _ => h₂ i)
  have hcalc : affineBoundaryClearedPencil u y w a b cut p q
        (cellIncidenceAffineCoordinates d.1) d.2 t =
      pluckerClearedPencil a b cut F₂.val F₃.val B₂.val.val B₃.val.val t := by
    simp only [affineBoundaryClearedPencil, cellIncidenceAffineCoordinates,
      Sum.elim_inl, Sum.elim_inr, upperMatrixLinear_coordinates d.1.secondBorel.prop,
      upperMatrixLinear_coordinates d.1.thirdBorel.prop]
    rfl
  rw [hcalc, ← pluckerPencil_clearing a b cut F₁ F₂ F₃ B₂ B₃ t, mul_eq_zero,
    or_iff_right hp]

end SchubertIntersections
