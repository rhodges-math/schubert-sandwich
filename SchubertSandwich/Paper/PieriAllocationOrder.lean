import SchubertSandwich.Paper.PieriForwardLength
import SchubertSandwich.Permanents.AllocationMatrix
import Mathlib.Data.Fintype.Sort

/-! # A fixed order of the two jobs at each site

Each allocation fibre has cardinality two. Its increasing enumeration gives
one fixed job order, site by site, without assigning an extra ordering choice
to the allocation itself.
-/

noncomputable section

namespace Sandwich

open Permanents SchubertIntersections Schubert.FinPermutation

/-- Enumerate the two jobs at a site in increasing job order. -/
def pieriAllocationFibreOrder {m : ℕ} (a : AllocationIntervals m)
    (assignment : a.Allocation) (site : Fin m) :
    Fin 2 ≃o {job : Fin (2 * m) // assignment.val job = site} :=
  monoEquivOfFin _ (by
    rw [← Nat.card_eq_fintype_card]
    exact assignment.property.2 site)

/-- Read the two ordered jobs at each site as a permutation of all jobs. -/
def pieriAllocationOrder {m : ℕ} (a : AllocationIntervals m) (assignment : a.Allocation) :
    Equiv.Perm (Fin (2 * m)) :=
  (twoPlaceEquiv m).trans ((Equiv.sigmaCongrRight (fun site =>
    (pieriAllocationFibreOrder a assignment site).toEquiv)).trans
      (Equiv.sigmaFiberEquiv assignment.val))

/-- The position of a job in the fixed order records its allocated site. -/
theorem pieriAllocationOrder_site {m : ℕ} (a : AllocationIntervals m)
    (assignment : a.Allocation) (i : Fin (2 * m)) :
    assignment.val (pieriAllocationOrder a assignment i) = (twoPlaceEquiv m i).1 :=
  (pieriAllocationFibreOrder a assignment (twoPlaceEquiv m i).1 (twoPlaceEquiv m i).2).property

/-- Both consecutive slots of a site read jobs allocated to that site. -/
theorem pieriAllocationOrder_pair_site {m : ℕ} (a : AllocationIntervals m)
    (assignment : a.Allocation) (site : Fin m) (slot : Fin 2) :
    assignment.val (pieriAllocationOrder a assignment
      ⟨2 * site.val + slot.val, by have := site.isLt; have := slot.isLt; omega⟩) = site := by
  have h := pieriAllocationOrder_site a assignment
    ⟨2 * site.val + slot.val, by have := site.isLt; have := slot.isLt; omega⟩
  apply Fin.ext
  have hv := congrArg Fin.val h
  rw [AllocationIntervals.column_site] at hv
  change _ = (2 * site.val + slot.val) / 2 at hv
  have := slot.isLt
  omega

/-- Every ordered job is allowed at the site of its consecutive pair of slots. -/
theorem pieriAllocationOrder_pair_allowed {m : ℕ} (a : AllocationIntervals m)
    (assignment : a.Allocation) (site : Fin m) (slot : Fin 2) :
    a.allowed (pieriAllocationOrder a assignment
      ⟨2 * site.val + slot.val, by have := site.isLt; have := slot.isLt; omega⟩) site := by
  have h := assignment.property.1 (pieriAllocationOrder a assignment
    ⟨2 * site.val + slot.val, by have := site.isLt; have := slot.isLt; omega⟩)
  rwa [pieriAllocationOrder_pair_site] at h

end Sandwich
