import SchubertSandwich.SchubertIntersections.ZariskiTopology
import SchubertSandwich.FlagVarieties.Schubert.Basic
import SchubertSandwich.SchubertIntersections.ForMathlib.IdealSupport
import Mathlib.Order.CompleteLattice.Finset

/-!
# Analytic points of Schubert varieties and their boundaries

These point sets are the supports of the carried scheme-theoretic
orbit closures and Schubert boundary unions. Their analytic closedness follows
from the continuous map from complex analytic flags to Zariski scheme points.

## Main definitions

* `schubertSet` is the complex point set of a Schubert variety.
* `schubertBoundarySet` is the complex point set of its Schubert boundary union.

## Main results

* `isClosed_schubertSet` and `isClosed_schubertBoundarySet` give analytic closedness.
-/

noncomputable section

namespace SchubertIntersections

open AlgebraicGeometry FlagVarieties

/-- Complex analytic flags lying in the support of a flag-scheme ideal sheaf. -/
def flagIdealSet {n : ℕ} (I : (FlagScheme ℂ n).IdealSheafData) :
    Set (CoordinateFlag ℂ n) :=
  {P | FlagScheme.ofRingFlag ℂ P (IsLocalRing.closedPoint ℂ) ∈ I.support}

/-- The complex analytic point set of a flag-scheme ideal support is closed. -/
theorem isClosed_flagIdealSet {n : ℕ} (I : (FlagScheme ℂ n).IdealSheafData) :
    IsClosed (flagIdealSet I) :=
  isClosed_preimage_flagScheme I.support.isClosed

/-- Intersecting two flag ideal sheaves takes the union of their complex point sets. -/
theorem flagIdealSet_inf {n : ℕ} (I J : (FlagScheme ℂ n).IdealSheafData) :
    flagIdealSet (I ⊓ J) = flagIdealSet I ∪ flagIdealSet J := by
  ext P
  change (FlagScheme.ofRingFlag ℂ P (IsLocalRing.closedPoint ℂ) ∈ (I ⊓ J).support) ↔ _
  rw [Scheme.IdealSheafData.support_inf]
  rfl

/-- The unit ideal sheaf has no complex flag points. -/
theorem flagIdealSet_top (n : ℕ) :
    flagIdealSet (⊤ : (FlagScheme ℂ n).IdealSheafData) = ∅ := by
  ext P
  change (FlagScheme.ofRingFlag ℂ P (IsLocalRing.closedPoint ℂ) ∈
    (⊤ : (FlagScheme ℂ n).IdealSheafData).support) ↔ False
  rw [Scheme.IdealSheafData.support_top]
  rfl

/-- A finite scheme-theoretic union has the union of its complex flag point sets. -/
theorem flagIdealSet_biInf_finset {n : ℕ} {α : Type*} (S : Finset α)
    (I : α → (FlagScheme ℂ n).IdealSheafData) :
    flagIdealSet (⨅ i ∈ S, I i) = ⋃ i ∈ S, flagIdealSet (I i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.notMem_empty, iInf_false, iInf_top, flagIdealSet_top,
      Set.iUnion_false, Set.iUnion_empty]
  | @insert i S hi ih =>
      rw [Finset.iInf_insert, flagIdealSet_inf, ih, Finset.set_biUnion_insert]

/-- Complex analytic flags whose scheme points lie on the Schubert orbit closure. -/
def schubertSet {n : ℕ} (w : Equiv.Perm (Fin n)) : Set (CoordinateFlag ℂ n) :=
  flagIdealSet (schubertVariety ℂ n w)

/-- Complex analytic flags on the union of the strictly smaller Schubert orbit closures. -/
def schubertBoundarySet {n : ℕ} (w : Equiv.Perm (Fin n)) : Set (CoordinateFlag ℂ n) :=
  flagIdealSet (schubertBoundary ℂ n w)

/-- The Schubert variety has a closed point set in the analytic flag space. -/
theorem isClosed_schubertSet {n : ℕ} (w : Equiv.Perm (Fin n)) :
    IsClosed (schubertSet w) :=
  isClosed_flagIdealSet (schubertVariety ℂ n w)

/-- The Schubert boundary union has a closed analytic point set. -/
theorem isClosed_schubertBoundarySet {n : ℕ} (w : Equiv.Perm (Fin n)) :
    IsClosed (schubertBoundarySet w) :=
  isClosed_flagIdealSet (schubertBoundary ℂ n w)

end SchubertIntersections
