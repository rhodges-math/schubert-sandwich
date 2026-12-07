import SchubertSandwich.SchubertIntersections.GoodProjection

/-!
# Finite Schubert intersections over good parameters

Projection fibers identify with the flag intersections themselves. Thus
nonexceptional Schubert intersections are finite, and their cardinality is
locally constant, including the value zero on empty fibers.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties Schubert

/-- The intersection flags for one fixed and two translated Schubert varieties. -/
def schubertIntersectionSet {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ) :
    Set (CoordinateFlag ℂ n) := {P | (P, gh) ∈ schubertIncidence u v w}

/-- A fiber of the good-base projection is exactly the corresponding flag intersection. -/
def goodProjectionFiberEquiv {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n)))
    (gh : ↥((exceptionalParameters u v w hbalanced)ᶜ)) :
    ((goodIncidenceProjection u v w hbalanced) ⁻¹' {gh}) ≃
      schubertIntersectionSet u v w gh.val where
  toFun z := by
    have hz : goodIncidenceProjection u v w hbalanced z.val = gh := z.prop
    have hparameters : schubertIncidenceProjection u v w z.val.val = gh.val :=
      congrArg Subtype.val hz
    refine ⟨z.val.val.val.1, ?_⟩
    change (z.val.val.val.1, gh.val) ∈ schubertIncidence u v w
    have hinc := z.val.val.prop
    change (z.val.val.val.1, schubertIncidenceProjection u v w z.val.val) ∈
      schubertIncidence u v w at hinc
    simpa only [hparameters] using hinc
  invFun P := ⟨⟨⟨(P.val, gh.val), P.prop⟩, gh.prop⟩, rfl⟩
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    change (z.val.val.val.1, gh.val) = z.val.val.val
    apply Prod.ext
    · rfl
    · have hz : goodIncidenceProjection u v w hbalanced z.val = gh := z.prop
      exact (congrArg Subtype.val hz).symm
  right_inv P := Subtype.ext rfl

/-- The finite projection fiber and Schubert intersection have the same cardinality. -/
theorem goodIncidenceProjection.card_fiber {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n)))
    (gh : ↥((exceptionalParameters u v w hbalanced)ᶜ)) :
    Nat.card ((goodIncidenceProjection u v w hbalanced) ⁻¹' {gh}) =
      Nat.card (schubertIntersectionSet u v w gh.val) :=
  Nat.card_congr (goodProjectionFiberEquiv u v w hbalanced gh)

/-- Every Schubert intersection above a nonexceptional matrix pair is finite. -/
theorem schubertIntersectionSet.finite_on_good {n : ℕ}
    (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n)))
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hgh : gh ∉ exceptionalParameters u v w hbalanced) :
    (schubertIntersectionSet u v w gh).Finite := by
  let y : ↥((exceptionalParameters u v w hbalanced)ᶜ) := ⟨gh, hgh⟩
  have : Finite ((goodIncidenceProjection u v w hbalanced) ⁻¹' {y}) :=
    (finite_goodIncidenceProjection_fiber u v w hbalanced y).to_subtype
  have : Finite (schubertIntersectionSet u v w gh) :=
    Finite.of_surjective (goodProjectionFiberEquiv u v w hbalanced y)
      (goodProjectionFiberEquiv u v w hbalanced y).surjective
  exact Set.toFinite _

/-- The finite-intersection cardinality is locally constant on the good parameter base. -/
theorem schubertIntersectionCard.locallyConstant {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))) :
    IsLocallyConstant (fun gh : ↥((exceptionalParameters u v w hbalanced)ᶜ) =>
      Nat.card (schubertIntersectionSet u v w gh.val)) := by
  have hcover := proper_isCoveringMap (isProperMap_goodIncidenceProjection u v w hbalanced)
    (goodIncidenceProjection.isLocalHomeomorph u v w hbalanced)
  have hlocal := covering_fiber_card_locally_constant hcover
  have heq : (fun gh : ↥((exceptionalParameters u v w hbalanced)ᶜ) =>
      Nat.card ((goodIncidenceProjection u v w hbalanced) ⁻¹' {gh})) =
      fun gh => Nat.card (schubertIntersectionSet u v w gh.val) := by
    funext gh
    exact goodIncidenceProjection.card_fiber u v w hbalanced gh
  exact heq ▸ hlocal

end SchubertIntersections
