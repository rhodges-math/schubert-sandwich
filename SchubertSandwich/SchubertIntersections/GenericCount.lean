import SchubertSandwich.SchubertIntersections.GoodConnectedness

/-!
# The genuine generic Schubert intersection count

Properness, the nonsingular cell-coordinate Jacobian, and connectedness of
the good parameter locus prove a constant finite number of intersection
flags. This defines the generic count, including zero when the generic fiber
is empty. The count is independent of the parameter and of any smaller good
polynomial open used to compute it.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties Schubert

/-- All nonexceptional intersections of a balanced triple have the same cardinality. -/
theorem schubertIntersectionCard_eq_on_good {n : ℕ}
    (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n)))
    {gh kl : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ}
    (hgh : gh ∉ exceptionalParameters u v w hbalanced)
    (hkl : kl ∉ exceptionalParameters u v w hbalanced) :
    Nat.card (schubertIntersectionSet u v w gh) =
      Nat.card (schubertIntersectionSet u v w kl) := by
  have : PathConnectedSpace ↥((exceptionalParameters u v w hbalanced)ᶜ) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_goodParameters u v w hbalanced)
  exact (schubertIntersectionCard.locallyConstant u v w hbalanced).apply_eq_of_preconnectedSpace
    ⟨gh, hgh⟩ ⟨kl, hkl⟩

/-- The generic number of flags in a balanced Schubert intersection.

This is the generic intersection definition of the Schubert structure constant.
-/
def genericIntersectionCount {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))) : ℕ :=
  Nat.card (schubertIntersectionSet u v w
    (Classical.choose (exists_not_mem_exceptionalParameters u v w hbalanced)))

/-- Every nonexceptional parameter computes the generic count. -/
theorem schubertIntersectionSet.card_generic {n : ℕ}
    (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n)))
    (gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ)
    (hgh : gh ∉ exceptionalParameters u v w hbalanced) :
    Nat.card (schubertIntersectionSet u v w gh) =
      genericIntersectionCount u v w hbalanced :=
  schubertIntersectionCard_eq_on_good u v w hbalanced hgh
    (Classical.choose_spec (exists_not_mem_exceptionalParameters u v w hbalanced))

/-- A nonzero entry polynomial certifies finite regular intersections with the generic count. -/
theorem genericIntersectionCount_spec {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (hbalanced : FinPermutation.length u + FinPermutation.length v +
      FinPermutation.length w = 2 * FinPermutation.length (Fin.revPerm : Equiv.Perm (Fin n))) :
    ∃ p : MvPolynomial (MatrixPairIndex n) ℂ, p ≠ 0 ∧
      ∀ gh : Matrix.GeneralLinearGroup (Fin n) ℂ × Matrix.GeneralLinearGroup (Fin n) ℂ,
        MvPolynomial.aeval (matrixPairEntries (gh.1.val, gh.2.val)) p ≠ 0 →
          (schubertIntersectionSet u v w gh).Finite ∧
          Nat.card (schubertIntersectionSet u v w gh) = genericIntersectionCount u v w hbalanced ∧
          ∀ P : schubertIntersectionSet u v w gh,
            (⟨(P.val, gh), P.prop⟩ : schubertIncidence u v w) ∈
              cellIncidenceSchubertPoint '' regularCellCoordinateSet u v w hbalanced := by
  obtain ⟨p, hp, hgood⟩ := exists_exceptionalPolynomial u v w hbalanced
  refine ⟨p, hp, fun gh hgh => ?_⟩
  have hnonexceptional := hgood gh hgh
  refine ⟨schubertIntersectionSet.finite_on_good u v w hbalanced gh
    hnonexceptional,
    schubertIntersectionSet.card_generic u v w hbalanced gh
      hnonexceptional, ?_⟩
  intro P
  exact regularCellImage_of_not_exceptional u v w hbalanced
    ⟨(P.val, gh), P.prop⟩ hnonexceptional

end SchubertIntersections
