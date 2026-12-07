import SchubertSandwich.SchubertIntersections.PluckerBoundaryPoint
import SchubertSandwich.SchubertIntersections.PluckerPencilPoint
import SchubertSandwich.SchubertIntersections.MonkPencilZero
import SchubertSandwich.SchubertIntersections.GoodProjection

/-! # Regularity of the zero member of a generic Plücker pencil

Every zero-member flag belongs to a crossing-cover intersection. Generic
balanced transversality gives its regular cell coordinates, and the simple
normal Plücker coefficient places the point in the full regular region.
-/

noncomputable section

namespace SchubertIntersections.AlgebraicIncidence

open AlgebraicGeometry CategoryTheory FlagVarieties
open Schubert.FinPermutation

attribute [local irreducible] pencilAmbientPoint pencilRegularRegion monkPencilMember

private local instance zeroPencilAlgebra : Algebra (Polynomial ℂ) ℂ :=
  (Polynomial.evalRingHom (0 : ℂ)).toAlgebra

/-- Generic endpoint intersections give regular polynomial-base points on the zero pencil member. -/
theorem pencil_zero_regular_of_good {n : ℕ} (cut : Fin (n - 1))
    (u v w : Equiv.Perm (Fin n)) (hdegree : length w = length u + length v + 1)
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hshort : matrixPairEntries (gh.1.val, gh.2.val) ∉ shortIncidenceParameterImages n)
    (hgood : monkEndpointGood cut u v w hdegree gh)
    (P : CoordinateFlag ℂ n) (hP : P ∈ monkPencilMember cut u v w gh 0) :
    pencilAmbientPoint 0 P gh (IsLocalRing.closedPoint ℂ) ∈
      pencilRegularRegion (u.trans Fin.revPerm) (v.trans Fin.revPerm) w cut
        (monkPencil_dimension u v w hdegree) := by
  rw [monkPencilMember_zero cut u v w hdegree gh hshort] at hP
  obtain ⟨⟨a, ha⟩, hPa⟩ := Set.mem_iUnion.mp hP
  let U := u.trans Fin.revPerm
  let Y := a.trans Fin.revPerm
  let hb := balanced_schubertCell_lengths u a w (monkSecond_balanced hdegree ha)
  let z : schubertIncidence U Y w := ⟨(P, gh), hPa⟩
  have hreg := regularCellImage_of_not_exceptional U Y w hb z (hgood.1 a ha)
  obtain ⟨c, hc, hcz⟩ := hreg
  have hPc : cellFlag U c.first = P :=
    congrArg (fun x : schubertIncidence U Y w => x.val.1) hcz
  have hGc : cellIncidenceParameters c = gh :=
    congrArg (fun x : schubertIncidence U Y w => x.val.2) hcz
  have hJ : MvPolynomial.aeval (cellIncidenceAffineCoordinates c)
      (incidenceJacobianPolynomial U Y w hb) ≠ 0 := hc
  have hrev := ha.reverse
  obtain ⟨⟨p, r⟩, hs, hV⟩ := hrev
  have hd : length U + length (Y * Equiv.swap p r) + length w =
      2 * length (Fin.revPerm : Equiv.Perm (Fin n)) + 1 := by
    rw [← hV]
    exact monkPencil_dimension u v w hdegree
  let t := pencilAmbientPoint 0 (cellFlag U c.first) (cellIncidenceParameters c)
  have ht₁ : t ≫ flagProjection (Polynomial ℂ) n =
      FlagScheme.ofRingFlag (Polynomial ℂ) (cellFlag U c.first) := by
    rw [pencilAmbientPoint_flag]
    rfl
  have ht₂ : t ≫ translated₂ (Polynomial ℂ) n =
      FlagScheme.ofRingFlag (Polynomial ℂ) (cellFlag Y c.second) := by
    rw [pencilAmbientPoint_translated₂]
    have he : inverseTranslateSecond n (cellFlag U c.first, cellIncidenceParameters c) =
        cellFlag Y c.second := cellIncidencePoint_secondFlag c
    rw [he]
    rfl
  have ht₃ : t ≫ translated₃ (Polynomial ℂ) n =
      FlagScheme.ofRingFlag (Polynomial ℂ) (cellFlag w c.third) := by
    rw [pencilAmbientPoint_translated₃]
    have he : inverseTranslateThird n (cellFlag U c.first, cellIncidenceParameters c) =
        cellFlag w c.third := cellIncidencePoint_thirdFlag c
    rw [he]
    rfl
  obtain ⟨q, hq, h₁, h₂, h₃⟩ := exists_chartPoint_of_flags t
    (cellFlag U c.first) (cellFlag Y c.second) (cellFlag w c.third)
    (cellFlag_inBigCell U c.first) (cellFlag_inBigCell Y c.second)
    (cellFlag_inBigCell w c.third) ht₁ ht₂ ht₃
  have hr := boundaryChartPoint_regular U Y w cut p r hs hb hd c hJ q hq h₁ h₂ h₃
  change v.trans Fin.revPerm = Y * Equiv.swap p r at hV
  have htransport (V : Equiv.Perm (Fin n))
      (hVdim : length U + length V + length w =
        2 * length (Fin.revPerm : Equiv.Perm (Fin n)) + 1)
      (hVeq : V = Y * Equiv.swap p r) :
      pencilAmbientPoint 0 (cellFlag U c.first) (cellIncidenceParameters c)
        (IsLocalRing.closedPoint ℂ) ∈ pencilRegularRegion U V w cut hVdim := by
    subst V
    exact hr
  have hr' := htransport (v.trans Fin.revPerm) (monkPencil_dimension u v w hdegree) hV
  simpa only [U, hPc, hGc] using hr'

end SchubertIntersections.AlgebraicIncidence
