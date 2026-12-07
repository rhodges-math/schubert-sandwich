import SchubertSandwich.SchubertIntersections.GoodParameters
import SchubertSandwich.SchubertIntersections.RegularProjection
import SchubertSandwich.SchubertIntersections.FiberCardinality
import SchubertSandwich.SchubertIntersections.ForMathlib.TargetRestriction

/-!
# Proper local homeomorphism over the good parameter base

Every intersection over a nonexceptional parameter lies in the open
cells and has nonsingular polynomial Jacobian. The restricted proper incidence
projection is thus a local homeomorphism and has finite fibers, including zero.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties Schubert AlgebraicIncidence

/-- Every good-incidence point is in the regular cell-coordinate chart. -/
theorem regularCellImage_of_not_exceptional {n : ℕ}
    (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n)))
    (q : schubertIncidence u v w)
    (hgood : schubertIncidenceProjection u v w q ∉ exceptionalParameters u v w hbalanced) :
    q ∈ cellIncidenceSchubertPoint '' regularCellCoordinateSet u v w hbalanced := by
  have hbound : schubertIncidenceProjection u v w q ∉ boundaryParameters u v w :=
    fun h => hgood ((mem_exceptionalParameters_iff u v w hbalanced _).mpr (Or.inl h))
  have hopen := mem_openCellIncidence_of_not_boundary u v w q.prop hbound
  obtain ⟨c, hc⟩ := cellIncidencePoint_surjective u v w ⟨q.val, hopen⟩
  have hambient : (cellIncidencePoint c).val = q.val :=
    congrArg (fun p : openCellIncidence u v w => p.val) hc
  have hpoint : cellIncidenceSchubertPoint c = q := Subtype.ext hambient
  have hparameters : cellIncidenceParameters c = schubertIncidenceProjection u v w q :=
    congrArg (schubertIncidenceProjection u v w) hpoint
  refine ⟨c, ?_, hpoint⟩
  intro hJ
  apply hgood
  apply (mem_exceptionalParameters_iff u v w hbalanced _).mpr
  apply Or.inr
  apply (mem_criticalParameters_iff u v w hbalanced _).mpr
  refine ⟨cellFlag u c.first, ?_⟩
  have hcrit := (cellPoint_mem_criticalClosure_iff c hbalanced).mpr hJ
  simpa only [hparameters] using hcrit

/-- The projection is a local homeomorphism at every point over a good parameter. -/
theorem schubertIncidenceProjection.isLocalHomeomorphOn_good {n : ℕ}
    (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))) :
    IsLocalHomeomorphOn (schubertIncidenceProjection u v w)
      ((schubertIncidenceProjection u v w) ⁻¹' (exceptionalParameters u v w hbalanced)ᶜ) :=
  (schubertIncidenceProjection.isLocalHomeomorphOn_regular u v w hbalanced).mono
    (fun q hq => regularCellImage_of_not_exceptional u v w hbalanced q hq)

/-- The incidence projection restricted to the full good parameter preimage. -/
def goodIncidenceProjection {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))) :=
  ((exceptionalParameters u v w hbalanced)ᶜ).restrictPreimage (schubertIncidenceProjection u v w)

/-- Restricting the proper projection to the good base preserves properness. -/
theorem isProperMap_goodIncidenceProjection {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))) :
    IsProperMap (goodIncidenceProjection u v w hbalanced) :=
  (isProperMap_schubertIncidenceProjection u v w).restrictPreimage _

/-- The proper good-base projection is a local homeomorphism. -/
theorem goodIncidenceProjection.isLocalHomeomorph {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))) :
    IsLocalHomeomorph (goodIncidenceProjection u v w hbalanced) :=
  (schubertIncidenceProjection.isLocalHomeomorphOn_good u v w hbalanced).restrictPreimage

/-- Every fiber of the good-base incidence projection is finite. -/
theorem finite_goodIncidenceProjection_fiber {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n)))
    (gh : ↥((exceptionalParameters u v w hbalanced)ᶜ)) :
    ((goodIncidenceProjection u v w hbalanced) ⁻¹' {gh}).Finite :=
  proper_fiber_finite (isProperMap_goodIncidenceProjection u v w hbalanced)
    (goodIncidenceProjection.isLocalHomeomorph u v w hbalanced) gh

end SchubertIntersections
