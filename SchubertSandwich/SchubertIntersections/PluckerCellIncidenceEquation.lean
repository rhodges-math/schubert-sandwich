import SchubertSandwich.SchubertIntersections.PluckerPencilPolynomial
import SchubertSandwich.SchubertIntersections.PluckerPencilLocus
import SchubertSandwich.SchubertIntersections.SchubertIncidenceCharts

/-! # The pencil equation in ordinary incidence coordinates

The two upper-unit characters are nonzero, so the polynomial cleared equation
vanishes exactly when the represented flag belongs to its common-frame pencil.
-/

namespace SchubertIntersections

open FlagVarieties

/-- On a cell-incidence chart, pencil membership is the vanishing of its cleared polynomial. -/
theorem cellIncidencePoint_pencil_iff {n : ℕ} (u v w a b : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (c : CellIncidenceCoordinates u v w) (t : ℂ) :
    cellFlag u c.first ∈ pluckerPencilSet a b cut
      ((cellIncidenceParameters c).1⁻¹).val ((cellIncidenceParameters c).2⁻¹).val t ↔
      affineClearedPencil u v w a b cut (cellIncidenceAffineCoordinates c) t = 0 := by
  let χ₂ := ∏ i : Fin (cut.val + 1), c.secondBorel.val.val
    (pluckerCutColumns cut i) (pluckerCutColumns cut i)
  let χ₃ := ∏ i : Fin (cut.val + 1), c.thirdBorel.val.val
    (pluckerCutColumns cut i) (pluckerCutColumns cut i)
  have hχ₂ : χ₂ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => upperUnits_diag_ne_zero c.secondBorel _)
  have hχ₃ : χ₃ ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun _ _ => upperUnits_diag_ne_zero c.thirdBorel _)
  have hclear := pluckerPencil_clearing a b cut
    (cellFrame u c.first) (cellFrame v c.second) (cellFrame w c.third)
    c.secondBorel c.thirdBorel t
  have hQ : affineClearedPencil u v w a b cut (cellIncidenceAffineCoordinates c) t =
      pluckerClearedPencil a b cut (cellMatrix v c.second) (cellMatrix w c.third)
        c.secondBorel.val.val c.thirdBorel.val.val t := by
    dsimp only [affineClearedPencil, cellIncidenceAffineCoordinates,
      Sum.elim_inl, Sum.elim_inr]
    rw [upperMatrixLinear_coordinates c.secondBorel.property,
      upperMatrixLinear_coordinates c.thirdBorel.property]
  change χ₂ * χ₃ * pluckerPencil a b cut
    ((cellIncidenceParameters c).1⁻¹).val ((cellIncidenceParameters c).2⁻¹).val t
      (cellMatrix u c.first) =
    pluckerClearedPencil a b cut (cellMatrix v c.second) (cellMatrix w c.third)
      c.secondBorel.val.val c.thirdBorel.val.val t at hclear
  rw [← hQ] at hclear
  change matrixFlag (cellMatrix u c.first) _ ∈ _ ↔ _
  rw [matrixFlag_mem_pluckerPencilSet_iff]
  rw [← hclear, mul_eq_zero]
  simp only [mul_ne_zero hχ₂ hχ₃, false_or]

end SchubertIntersections
