import SchubertSandwich.SchubertIntersections.FrameEquality
import Mathlib.Topology.Algebra.ProperAction.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Compact Hausdorff topology on complete complex flags

Complete flags identify with unitary frames modulo the closed subgroup of
diagonal unitary matrices. This gives their compact Hausdorff topology.

## Main definitions

* `flagQuotientEquiv` identifies unitary frame cosets with complete flags.
* `completeFlagTopology` transports the quotient topology to complete flags.

## Main results

* `completeFlagCompactSpace` and `completeFlagT2Space` give compactness and separation.
* `continuous_unitaryFlag` gives continuity of the unitary frame projection.
-/

noncomputable section

namespace SchubertIntersections

open Schubert.Geometry

/-- Complete complex flags are unitary frames modulo diagonal unitary matrices. -/
def flagQuotientEquiv (n : ℕ) :
    (Matrix.unitaryGroup (Fin n) ℂ ⧸ diagonalUnitarySubgroup (Fin n) ℂ) ≃ CompleteFlag ℂ n := by
  let f : (Matrix.unitaryGroup (Fin n) ℂ ⧸ diagonalUnitarySubgroup (Fin n) ℂ) →
      CompleteFlag ℂ n := Quotient.lift unitaryFlag fun U V h =>
        (unitaryFlag_eq_iff U V).mpr (QuotientGroup.leftRel_apply.mp h)
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b
    refine Quotient.inductionOn₂ a b fun U V h => ?_
    apply Quotient.sound
    exact QuotientGroup.leftRel_apply.mpr ((unitaryFlag_eq_iff U V).mp h)
  · intro F
    obtain ⟨U, hU⟩ := unitaryFlag_surjective n F
    exact ⟨QuotientGroup.mk U, hU⟩

/-- The topology on complete complex flags transported from their unitary frame cosets. -/
instance completeFlagTopology (n : ℕ) : TopologicalSpace (CompleteFlag ℂ n) :=
  TopologicalSpace.induced (flagQuotientEquiv n).symm inferInstance

/-- The unitary frame quotient and the complete flag space are homeomorphic. -/
def flagQuotientHomeomorph (n : ℕ) :
    (Matrix.unitaryGroup (Fin n) ℂ ⧸ diagonalUnitarySubgroup (Fin n) ℂ) ≃ₜ CompleteFlag ℂ n :=
  ((flagQuotientEquiv n).symm.toHomeomorphOfIsInducing ⟨rfl⟩).symm

/-- The frame quotient homeomorphism sends a matrix coset to its complete flag. -/
theorem flagQuotientHomeomorph_apply_mk {n : ℕ} (U : Matrix.unitaryGroup (Fin n) ℂ) :
    flagQuotientHomeomorph n (QuotientGroup.mk U) = unitaryFlag U := rfl

/-- The complete complex flag space is compact. -/
instance completeFlagCompactSpace (n : ℕ) : CompactSpace (CompleteFlag ℂ n) := by
  let : CompactSpace (Matrix.unitaryGroup (Fin n) ℂ) :=
    isCompact_iff_compactSpace.mp isCompact_unitaryGroup
  exact (flagQuotientHomeomorph n).compactSpace

/-- The complete complex flag space is Hausdorff. -/
instance completeFlagT2Space (n : ℕ) : T2Space (CompleteFlag ℂ n) := by
  let : IsClosed (diagonalUnitarySubgroup (Fin n) ℂ : Set (Matrix.unitaryGroup (Fin n) ℂ)) :=
    isClosed_diagonalUnitarySubgroup
  exact (flagQuotientHomeomorph n).symm.isEmbedding.t2Space

/-- A unitary frame varies continuously with its flag of initial column spans. -/
theorem continuous_unitaryFlag (n : ℕ) : Continuous (unitaryFlag (n := n)) := by
  have h := (flagQuotientHomeomorph n).continuous.comp
    (QuotientGroup.continuous_mk (N := diagonalUnitarySubgroup (Fin n) ℂ))
  exact h.congr fun U => flagQuotientHomeomorph_apply_mk U

/-- The unitary frame projection is an open quotient map. -/
theorem isOpenQuotientMap_unitaryFlag (n : ℕ) :
    IsOpenQuotientMap (unitaryFlag (n := n)) := by
  let q : Matrix.unitaryGroup (Fin n) ℂ →
      (Matrix.unitaryGroup (Fin n) ℂ ⧸ diagonalUnitarySubgroup (Fin n) ℂ) := QuotientGroup.mk
  have heq : (flagQuotientHomeomorph n) ∘ q = unitaryFlag := by
    funext U
    exact flagQuotientHomeomorph_apply_mk U
  rw [← heq]
  exact (flagQuotientHomeomorph n).isOpenQuotientMap.comp
    QuotientGroup.isOpenQuotientMap_mk

end SchubertIntersections
