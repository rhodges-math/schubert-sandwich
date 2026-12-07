import SchubertSandwich.SchubertIntersections.PluckerPencilZeroRegular
import SchubertSandwich.SchubertIntersections.PluckerPencilIncidence

/-! # Finitely many exceptional values of the generic Plücker pencil

The generic zero member is regular, so the closed bad image on the affine
parameter line is proper. A proper closed subset of that line has only
finitely many complex evaluation points.
-/

noncomputable section

namespace SchubertIntersections.AlgebraicIncidence

open AlgebraicGeometry CategoryTheory FlagVarieties
open Schubert.FinPermutation

/-- Generic balanced endpoints exclude zero from the pencil's exceptional-value set. -/
theorem zero_notMem_pencilExceptional {n : ℕ} (cut : Fin (n - 1))
    (u v w : Equiv.Perm (Fin n)) (hdegree : length w = length u + length v + 1)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hshort : matrixPairEntries (gh.1.val, gh.2.val) ∉ shortIncidenceParameterImages n)
    (hgood : monkEndpointGood cut u v w hdegree gh) :
    0 ∉ pencilExceptionalValues (u.trans Fin.revPerm) (v.trans Fin.revPerm) w cut
      (monkPencil_dimension u v w hdegree) gh := by
  intro hbad
  obtain ⟨P, hI, hP, hnot⟩ := (pencilExceptionalValues_iff_flag
    (u.trans Fin.revPerm) (v.trans Fin.revPerm) w cut
      (monkPencil_dimension u v w hdegree) gh hshort 0).mp hbad
  exact hnot (pencil_zero_regular_of_good cut u v w hdegree gh hshort hgood P ⟨hI, hP⟩)

/-- The exceptional complex parameters of a generic degree-one incidence pencil form a
finite set. -/
theorem finite_pencilExceptionalValues {n : ℕ} (cut : Fin (n - 1))
    (u v w : Equiv.Perm (Fin n)) (hdegree : length w = length u + length v + 1)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hshort : matrixPairEntries (gh.1.val, gh.2.val) ∉ shortIncidenceParameterImages n)
    (hgood : monkEndpointGood cut u v w hdegree gh) :
    (pencilExceptionalValues (u.trans Fin.revPerm) (v.trans Fin.revPerm) w cut
      (monkPencil_dimension u v w hdegree) gh).Finite := by
  have hzero := zero_notMem_pencilExceptional cut u v w hdegree gh hshort hgood
  have hproper : pencilBadValues (u.trans Fin.revPerm) (v.trans Fin.revPerm) w cut
      (monkPencil_dimension u v w hdegree) gh ≠ Set.univ := by
    intro hall
    apply hzero
    change PrimeSpectrum.comap (Polynomial.evalRingHom (0 : ℂ)) (⊥ : PrimeSpectrum ℂ) ∈
      pencilBadValues (u.trans Fin.revPerm) (v.trans Fin.revPerm) w cut
        (monkPencil_dimension u v w hdegree) gh
    rw [hall]
    trivial
  exact finite_evaluation_points_of_closed _
    (isClosed_pencilBadValues (u.trans Fin.revPerm) (v.trans Fin.revPerm) w cut
      (monkPencil_dimension u v w hdegree) gh) hproper

end SchubertIntersections.AlgebraicIncidence
