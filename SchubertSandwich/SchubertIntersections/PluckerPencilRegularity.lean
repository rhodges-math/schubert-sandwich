import SchubertSandwich.SchubertIntersections.PluckerPencilFinite
import SchubertSandwich.SchubertIntersections.PluckerPencilRegularCoordinates
import SchubertSandwich.SchubertIntersections.PluckerPencilOpenProjection
import SchubertSandwich.SchubertIntersections.PluckerBoundaryRegularCoordinates
import SchubertSandwich.SchubertIntersections.PluckerBoundaryProjection

/-! # Regular projection away from finitely many pencil values

The algebraic regular region is covered by the ordinary incidence chart and
the transverse crossing-cover charts. Their polynomial scalar charts identify
the geometric projection as a local homeomorphism away from the finite bad set.
-/

noncomputable section

namespace SchubertIntersections

open AlgebraicGeometry CategoryTheory FlagVarieties Topology
open AlgebraicIncidence Schubert.FinPermutation

/-- The geometric pencil projection is locally invertible at every point in its regular region. -/
theorem pencilProjection_regularRegion {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (cut : Fin (n - 1)) (hdim : length u + length v + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)) + 1)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    IsLocalHomeomorphOn
      (pluckerPencilProjection v w cut (gh.1⁻¹).val (gh.2⁻¹).val
        (schubertIntersectionSet u v w gh))
      {z | pencilAmbientPoint z.val.2 z.val.1 gh (IsLocalRing.closedPoint ℂ) ∈
        pencilRegularRegion u v w cut hdim} := by
  intro z hz
  rw [pencilRegularRegion] at hz
  rcases hz with hmain | hboundary
  · obtain ⟨c, hpoint, hdet⟩ := pencilMain_regularCoordinates u v w cut hdim
      z.val.1 gh z.property.1 z.val.2 hmain
    have hfirst : cellFlag u c.first = z.val.1 :=
      congrArg (fun q : schubertIncidence u v w => q.val.1) hpoint
    have hpair : cellIncidenceParameters c = gh :=
      congrArg (fun q : schubertIncidence u v w => q.val.2) hpoint
    exact pencilMain_point_regular u v w v w cut hdim gh z c hfirst hpair hdet
  · simp only [Set.mem_iUnion] at hboundary
    obtain ⟨y, p, q, hs, hv, hboundary⟩ := hboundary
    subst v
    have hb : length u + length y + length w =
        2 * length (Fin.revPerm : Equiv.Perm (Fin n)) := by
      have hlen := hs.2.2.2
      change length (y * Equiv.swap p q) = length y + 1 at hlen
      omega
    obtain ⟨c, s, hpoint, hdet⟩ := boundaryRegularCoordinates u y w cut p q hs hb
      z.val.2 z.val.1 gh z.property.1 hboundary
    exact pencilBoundary_point_regular u y w (y * Equiv.swap p q) w
      cut p q hs hb gh z c s hpoint hdet

/-- A generic degree-one Schubert pencil has only finitely many exceptional values and zero
is regular. -/
theorem monkPencilProjection_regular {n : ℕ} (cut : Fin (n - 1))
    (u v w : Equiv.Perm (Fin n)) (hdegree : length w = length u + length v + 1)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hshort : matrixPairEntries (gh.1.val, gh.2.val) ∉ shortIncidenceParameterImages n)
    (hgood : monkEndpointGood cut u v w hdegree gh) :
    ∃ bad : Set ℂ, bad.Finite ∧ 0 ∉ bad ∧
      IsLocalHomeomorphOn
        (pluckerPencilProjection (v.trans Fin.revPerm) w cut (gh.1⁻¹).val (gh.2⁻¹).val
          (schubertIntersectionSet (u.trans Fin.revPerm) (v.trans Fin.revPerm) w gh))
        (pluckerPencilProjection (v.trans Fin.revPerm) w cut (gh.1⁻¹).val (gh.2⁻¹).val
          (schubertIntersectionSet (u.trans Fin.revPerm) (v.trans Fin.revPerm) w gh) ⁻¹' badᶜ) := by
  let bad := pencilExceptionalValues (u.trans Fin.revPerm) (v.trans Fin.revPerm) w cut
    (monkPencil_dimension u v w hdegree) gh
  refine ⟨bad, finite_pencilExceptionalValues cut u v w hdegree gh hshort hgood,
    zero_notMem_pencilExceptional cut u v w hdegree gh hshort hgood, ?_⟩
  apply (pencilProjection_regularRegion (u.trans Fin.revPerm) (v.trans Fin.revPerm) w
    cut (monkPencil_dimension u v w hdegree) gh).mono
  intro z hz
  change z.val.2 ∉ bad at hz
  by_contra hnot
  apply hz
  exact (pencilExceptionalValues_iff_flag (u.trans Fin.revPerm) (v.trans Fin.revPerm) w
    cut (monkPencil_dimension u v w hdegree) gh hshort z.val.2).mpr
      ⟨z.val.1, z.property.1, z.property.2, hnot⟩

end SchubertIntersections
