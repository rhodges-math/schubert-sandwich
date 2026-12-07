import SchubertSandwich.SchubertIntersections.PluckerCurves
import SchubertSandwich.FlagVarieties.Schubert.BorelAbsorption

/-! # Change of basis for a fundamental Plücker coordinate

Right multiplication by an upper triangular matrix acts on the initial column minor
by its initial diagonal product. For an invertible upper matrix this product is nonzero,
so its vanishing depends only on the flag represented by the frame.
-/

namespace SchubertIntersections

open Matrix
open scoped BigOperators

private theorem initial_submatrix_mul_upper {R : Type*} [CommRing R] {n r : ℕ}
    (h : r ≤ n) (I : Fin r → Fin n) (A B : Matrix (Fin n) (Fin n) R)
    (hB : B.IsUpperTriangular) :
    (A * B).submatrix I (Fin.castLEOrderEmb h) =
      A.submatrix I (Fin.castLEOrderEmb h) *
        B.submatrix (Fin.castLEOrderEmb h) (Fin.castLEOrderEmb h) := by
  ext i j
  let e := Fin.castLEOrderEmb h
  let f (k : Fin n) := A (I i) k * B k (e j)
  change (∑ k : Fin n, f k) = ∑ k : Fin r, f (e k)
  have hz : ∀ k ∈ (Finset.univ : Finset (Fin n)), k ∉ Finset.univ.image e → f k = 0 := by
    intro k _ hout
    have hk : r ≤ k.val := by
      by_contra hkr
      have hlt : k.val < r := by omega
      apply hout
      exact Finset.mem_image.mpr ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
    have hjk : e j < k := by
      change j.val < k.val
      have := j.isLt
      omega
    exact mul_eq_zero_of_right _ (hB hjk)
  calc
    _ = ∑ k ∈ Finset.univ.image e, f k :=
      (Finset.sum_subset (Finset.subset_univ _) hz).symm
    _ = _ := Finset.sum_image (fun a _ b _ hab => e.injective hab)

/-- An upper matrix scales a fundamental Plücker coordinate by its initial diagonal product. -/
theorem pluckerCoordinate_mul_upper {R : Type*} [CommRing R] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (cut : Fin (n - 1)) (A B : Matrix (Fin n) (Fin n) R)
    (hB : B.IsUpperTriangular) :
    pluckerCoordinate w (pluckerCutColumns cut) (A * B) =
      pluckerCoordinate w (pluckerCutColumns cut) A *
        ∏ i : Fin (cut.val + 1), B (pluckerCutColumns cut i) (pluckerCutColumns cut i) := by
  let J := pluckerCutColumns cut
  have hm : (A * B).submatrix (fun i => w (J i)) J =
      A.submatrix (fun i => w (J i)) J * B.submatrix J J := by
    exact initial_submatrix_mul_upper _ _ _ _ hB
  have hb : (B.submatrix J J).IsUpperTriangular := by
    intro i j hji
    exact hB (J.strictMono hji)
  change ((A * B).submatrix (fun i => w (J i)) J).det = _
  rw [hm, Matrix.det_mul, Matrix.det_of_isUpperTriangular hb]
  rfl

/-- Changing an invertible frame by an upper unit does not change coordinate vanishing. -/
theorem pluckerCoordinate_upperUnit_zero_iff {K : Type*} [Field K] {n : ℕ}
    (w : Equiv.Perm (Fin n)) (cut : Fin (n - 1)) (A : Matrix (Fin n) (Fin n) K)
    (b : UpperUnits n K) :
    pluckerCoordinate w (pluckerCutColumns cut) (A * b.val.val) = 0 ↔
      pluckerCoordinate w (pluckerCutColumns cut) A = 0 := by
  rw [pluckerCoordinate_mul_upper w cut A b.val.val b.prop]
  have hp : (∏ i : Fin (cut.val + 1),
      b.val.val (pluckerCutColumns cut i) (pluckerCutColumns cut i)) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => upperUnits_diag_ne_zero b _)
  simp only [mul_eq_zero, hp, or_false]

end SchubertIntersections
