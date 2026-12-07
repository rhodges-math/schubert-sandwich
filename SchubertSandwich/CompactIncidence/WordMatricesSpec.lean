import SchubertSandwich.CompactIncidence.SchubertMap
import SchubertSandwich.CompactIncidence.PolarSource

/-! # The three canonical word matrices

The canonical reduced expressions and radius–angle source blocks determine the three ordered
rotation products (3.4a), with the factors indexed by `f`. An empty expression gives the identity.
-/

namespace CompactIncidence

open Schubert.FinPermutation

/-- The three chosen reduced words, their matrix products and the empty-product convention. -/
theorem wordMatrices_spec :
  ∀ (n : ℕ), 2 ≤ n → ∀ (u v w : Equiv.Perm (Fin n))
    (hb : length w = length u + length v) (x : Fin (2 * (n * n)) → ℝ),
    let words := schubertWords u v w
    let X := schubertSourceReindex u v w hb x
    let z := sourceDisks words X
    let e := occurrenceIndexEquiv words
    (words.first = canonicalReducedWord (u.trans Fin.revPerm) ∧
      applyRightAdjacentWord (words.first.map adjacentPositionOfIndex) (Equiv.refl _) =
        u.trans Fin.revPerm ∧ words.first.length = length (u.trans Fin.revPerm)) ∧
    (words.second = canonicalReducedWord (v.trans Fin.revPerm) ∧
      applyRightAdjacentWord (words.second.map adjacentPositionOfIndex) (Equiv.refl _) =
        v.trans Fin.revPerm ∧ words.second.length = length (v.trans Fin.revPerm)) ∧
    (words.third = canonicalReducedWord w ∧
      applyRightAdjacentWord (words.third.map adjacentPositionOfIndex) (Equiv.refl _) = w ∧
        words.third.length = length w) ∧
    (∀ i, z i = (X (sourceIndexEquiv words (.inl i)) : ℂ) *
      unitPhase (X (sourceIndexEquiv words (.inr (.inl i))))) ∧
    diskWord words.first.get (fun i => z (e (.inl i))) =
      (List.ofFn fun i => diskRotation (words.first.get i) (z (e (.inl i)))).prod ∧
    diskWord words.second.get (fun i => z (e (.inr (.inl i)))) =
      (List.ofFn fun i => diskRotation (words.second.get i) (z (e (.inr (.inl i))))).prod ∧
    diskWord words.third.get (fun i => z (e (.inr (.inr i)))) =
      (List.ofFn fun i => diskRotation (words.third.get i) (z (e (.inr (.inr i))))).prod ∧
    ∀ a : Fin 0 → Fin (n - 1), diskWord a Fin.elim0 = 1 := by
  intro n _ u v w hb x
  dsimp only
  refine ⟨⟨rfl, canonicalReducedWord_product _, canonicalReducedWord_length _⟩,
    ⟨rfl, canonicalReducedWord_product _, canonicalReducedWord_length _⟩,
    ⟨rfl, canonicalReducedWord_product _, canonicalReducedWord_length _⟩,
    fun _ => rfl, rfl, rfl, rfl, ?_⟩
  intro a
  exact diskWord_nil a Fin.elim0

end CompactIncidence
