import SchubertSandwich.SchubertIntersections.CellCoordinates
import SchubertSandwich.FlagVarieties.TypeA.Permutations.Bruhat
import Mathlib.Data.Finset.Sort

/-!
# Unit pivot minors of affine cell representatives

Selecting columns in increasing order and their permutation pivot rows gives
a lower unitriangular matrix. Whenever a cell has enough southwest pivots,
one obtains a southwest minor with determinant one.

## Main results

* `cellMatrix_pivot_minor_det` computes every such pivot minor.
* `exists_cellMatrix_southwest_minor` selects a minor of any admissible size.
-/

noncomputable section

namespace SchubertIntersections

open Schubert

universe u

/-- An increasing selection of permutation pivots gives a determinant-one cell minor. -/
theorem cellMatrix_pivot_minor_det {R : Type u} [CommRing R] {n t : ℕ}
    (w : Equiv.Perm (Fin n)) (x : CellIndex w → R) (J : Fin t ↪o Fin n) :
    ((cellMatrix w x).submatrix (fun a => w (J a)) J).det = 1 := by
  have htri : ((cellMatrix w x).submatrix (fun a => w (J a)) J).IsLowerTriangular := by
    intro a b hab
    exact cellMatrix_before w x (J.strictMono (OrderDual.toDual_lt_toDual.mp hab))
  rw [Matrix.det_of_isLowerTriangular _ htri]
  apply Finset.prod_eq_one
  intro a _
  exact cellMatrix_pivot w x (J a)

/-- Enough southwest pivots supply a southwest minor with determinant one. -/
theorem exists_cellMatrix_southwest_minor {R : Type u} [CommRing R] {n t : ℕ}
    (w : Equiv.Perm (Fin n)) (x : CellIndex w → R) (p q : Fin n)
    (ht : t ≤ FinPermutation.bruhatRank w p q) :
    ∃ I J : Fin t → Fin n, (∀ a, q ≤ I a) ∧ (∀ b, J b ≤ p) ∧
      ((cellMatrix w x).submatrix I J).det = 1 := by
  let S := Finset.univ.filter fun i : Fin n => i ≤ p ∧ q ≤ w i
  have hS : t ≤ S.card := ht
  let J : Fin t ↪o Fin n := OrderEmbedding.ofStrictMono
    (fun a => S.orderEmbOfFin rfl (Fin.castLE hS a)) (by
      intro a b hab
      exact (S.orderEmbOfFin rfl).strictMono hab)
  have hmem (a : Fin t) : J a ∈ S :=
    S.orderEmbOfFin_mem rfl (Fin.castLE hS a)
  refine ⟨fun a => w (J a), J, ?_, ?_, cellMatrix_pivot_minor_det w x J⟩
  · intro a
    exact (Finset.mem_filter.mp (hmem a)).2.2
  · intro b
    exact (Finset.mem_filter.mp (hmem b)).2.1

end SchubertIntersections
