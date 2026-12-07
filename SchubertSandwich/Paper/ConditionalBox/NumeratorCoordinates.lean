import SchubertSandwich.Paper.ConditionalBox.BoxMap
import SchubertSandwich.CompactIncidence.SourceCoordinates

/-! # Rotation and phase indices in the signed Schubert box -/

noncomputable section

namespace Sandwich

open CompactIncidence Schubert.FinPermutation

local notation "d[" n "]" => (2 * (n * n))

/-- Transport the word-source coordinates to the ambient box in their existing order. -/
abbrev targetBoxSourceEmbedding {n : ℕ} (u v w : Equiv.Perm (Fin n))
    (bal : length w = length u + length v) :
    Fin (schubertWords u v w).dimension ↪ Fin d[n] :=
  (finCongr (schubertWords_dimension u v w bal)).toEmbedding

/-- An injective ambient reindexing preserves disjoint word and phase coordinate sets. -/
theorem targetBoxMappedSupports_disjoint {m d : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (left : α ↪ Fin m) (right : β ↪ Fin m) (ambient : Fin m ↪ Fin d)
    (h : Disjoint (Finset.univ.map left) (Finset.univ.map right)) :
    Disjoint (Finset.univ.map (left.trans ambient)) (Finset.univ.map (right.trans ambient)) := by
  rw [← Finset.map_map, ← Finset.map_map]
  exact (Finset.disjoint_map ambient).mpr h

/-- The sign-box lift preserves the source radius at the selected occurrence. -/
theorem targetBoxLift_source_radius {n : ℕ}
    (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v)
    (negative : Fin d[n] → Bool) (x : Fin d[n] → ℝ) (i : Fin (schubertWords u v w).size) :
    let a := sourceIndexEquiv (schubertWords u v w) (Sum.inl i)
    schubertSourceReindex u v w bal (targetBoxLift negative x) a =
      x (targetBoxSourceEmbedding u v w bal a) := by
  intro a
  let k := targetBoxSourceEmbedding u v w bal a
  change targetBoxLift negative x k = x k
  have hk : k.val < n * (n - 1) :=
    (schubertSource_radial_iff u v w bal k).mp ⟨i, rfl⟩
  exact ite_eq_left hk

/-- Every rotation angle and both terminal phase blocks use the signed rational angle lift. -/
theorem targetBoxLift_source_angle {n : ℕ}
    (u v w : Equiv.Perm (Fin n)) (bal : length w = length u + length v)
    (negative : Fin d[n] → Bool) (x : Fin d[n] → ℝ)
    (i : Fin (schubertWords u v w).size ⊕ (Fin n ⊕ Fin n)) :
    let a := sourceIndexEquiv (schubertWords u v w) (Sum.inr i)
    let k := targetBoxSourceEmbedding u v w bal a
    schubertSourceReindex u v w bal (targetBoxLift negative x) a =
      rationalSemicircleAngle (negative k) (x k) := by
  intro a k
  change targetBoxLift negative x k = _
  have hk : ¬ k.val < n * (n - 1) := by
    intro hr
    obtain ⟨j, hj⟩ := (schubertSource_radial_iff u v w bal k).mpr hr
    change targetBoxSourceEmbedding u v w bal (sourceIndexEquiv (schubertWords u v w) (Sum.inl j)) =
      targetBoxSourceEmbedding u v w bal (sourceIndexEquiv (schubertWords u v w) (Sum.inr i)) at hj
    cases (sourceIndexEquiv (schubertWords u v w)).injective
      ((targetBoxSourceEmbedding u v w bal).injective hj)
  exact ite_eq_right hk

end Sandwich
