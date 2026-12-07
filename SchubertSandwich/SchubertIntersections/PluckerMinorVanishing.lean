import SchubertSandwich.SchubertIntersections.PluckerTriangular

/-! # Upper triangular vanishing for exchanged Plücker pivots

A selected minor of an upper triangular matrix vanishes when its total row index
exceeds its total column index. Exchanging one initial pivot for a strictly larger
pivot has precisely this property.
-/

namespace SchubertIntersections

open FlagVarieties Matrix

variable {R : Type*} [CommRing R] {n r : ℕ}

/-- An upper triangular minor is zero if the sum of its selected row indices is larger. -/
theorem pluckerMinor_upper_eq_zero_of_sum_lt
    (A : Matrix (Fin n) (Fin n) R) (hA : A.IsUpperTriangular)
    (I J : Fin r → Fin n) (h : (∑ i, (J i).val) < ∑ i, (I i).val) :
    (A.submatrix I J).det = 0 := by
  rw [Matrix.det_apply']
  apply Finset.sum_eq_zero
  intro σ _
  have hex : ∃ i : Fin r, J i < I (σ i) := by
    by_contra hnot
    have hle : ∀ i : Fin r, (I (σ i)).val ≤ (J i).val := by
      intro i
      exact Nat.le_of_not_gt (fun hlt => hnot ⟨i, hlt⟩)
    have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin r))) => hle i)
    have hperm : (∑ i : Fin r, (I (σ i)).val) = ∑ i : Fin r, (I i).val :=
      Equiv.sum_comp σ (fun i => (I i).val)
    rw [hperm] at hs
    exact (not_le_of_gt h) hs
  obtain ⟨i, hi⟩ := hex
  have hz : (∏ j : Fin r, (A.submatrix I J) (σ j) j) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) (hA hi)
  rw [hz, mul_zero]

/-- Replacing one initial column pivot by a larger value makes the cell's upper minor vanish. -/
theorem pluckerCoordinate_upper_cross_zero
    (y : Equiv.Perm (Fin n)) (J : Fin r ↪o Fin n) (p : Fin r) (q : Fin n)
    (hq : q ∉ Set.range J) (hy : y (J p) < y q)
    (A : Matrix (Fin n) (Fin n) R) (hA : A.IsUpperTriangular) :
    pluckerCoordinate (y * Equiv.swap (J p) q) J (A * permMatrix n y) = 0 := by
  let I : Fin r → Fin n := fun i => (y * Equiv.swap (J p) q) (J i)
  let C : Fin r → Fin n := fun i => y (J i)
  have hp : I p = y q := by simp only [I, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have hother (i : Fin r) (hi : i ≠ p) : I i = C i := by
    have hqne : J i ≠ q := fun heq => hq ⟨i, heq⟩
    simp only [I, C, Equiv.Perm.mul_apply,
      Equiv.swap_apply_of_ne_of_ne (J.injective.ne hi) hqne]
  have herase : (∑ i ∈ Finset.univ.erase p, (I i).val) =
      ∑ i ∈ Finset.univ.erase p, (C i).val := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hother i (Finset.mem_erase.mp hi).1]
  have hsI := Finset.sum_erase_add (Finset.univ : Finset (Fin r))
    (fun i => (I i).val) (Finset.mem_univ p)
  have hsC := Finset.sum_erase_add (Finset.univ : Finset (Fin r))
    (fun i => (C i).val) (Finset.mem_univ p)
  have hsum : (∑ i, (C i).val) < ∑ i, (I i).val := by
    rw [herase, hp] at hsI
    have hpC : (C p).val < (y q).val := hy
    omega
  have hm : (A * permMatrix n y).submatrix I J = A.submatrix I C := by
    ext i j
    exact mul_permMatrix_apply A y _ _
  change ((A * permMatrix n y).submatrix I J).det = 0
  rw [hm]
  exact pluckerMinor_upper_eq_zero_of_sum_lt A hA I C hsum

end SchubertIntersections
