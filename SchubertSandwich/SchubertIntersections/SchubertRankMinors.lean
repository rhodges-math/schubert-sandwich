import SchubertSandwich.FlagVarieties.Schubert.Orbit
import SchubertSandwich.SchubertIntersections.ForMathlib.RectangularDeterminant

/-!
# Rank minors in the Schubert orbit kernel

The southwest submatrix of an upper-permutation-upper product factors through
the diagonal mask of the permutation's southwest pivots. Its oversized minors
therefore vanish over every commutative ring, including the universal Borel
pair ring. They belong to the proved kernel defining the Schubert pullback.

## Main definitions

* `coordinateMinor` is a minor of the localized generic matrix.

## Main results

* `coordinateMinor_mem_schubertOrbitIdeal` proves the universal minor vanishing.
* `schubertPreimageIdeal.coordinateMinor_mem` transfers it to the Schubert ideal.
-/

noncomputable section

namespace SchubertIntersections

open FlagVarieties Schubert

universe u v

/-- A minor of the general linear coordinate matrix. -/
def coordinateMinor (R : Type u) [CommRing R] (n : ℕ) {t : ℕ}
    (I J : Fin t → Fin n) : GLCoord R n :=
  ((genericMatrix R n).submatrix I J).det

/-- Coordinate minor evaluation is the corresponding minor of the evaluated matrix. -/
theorem coordinateMinor_eval {R : Type u} [CommRing R] {A : Type v} [CommRing A]
    [Algebra R A] {n t : ℕ} (g : Matrix (Fin n) (Fin n) A) (hg : IsUnit g.det)
    (I J : Fin t → Fin n) :
    glPointOfMatrix R g hg (coordinateMinor R n I J) = (g.submatrix I J).det := by
  rw [coordinateMinor, AlgHom.map_det]
  congr 1
  ext a b
  exact congrFun (congrFun (genericMatrix_map_glPointOfMatrix R g hg) (I a)) (J b)

/-- Right multiplication by a permutation frame permutes the columns by that permutation. -/
theorem mul_permMatrix_apply {R : Type u} [CommRing R] {n : ℕ}
    (b : Matrix (Fin n) (Fin n) R) (w : Equiv.Perm (Fin n)) (r c : Fin n) :
    (b * permMatrix (A := R) n w) r c = b r (w c) := by
  change (b * (w.symm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) R)) r c = _
  rw [PEquiv.mul_toMatrix_toPEquiv]
  rfl

/-- A southwest submatrix of a double-Borel product factors through its southwest pivot mask. -/
theorem submatrix_upper_perm_upper {R : Type u} [CommRing R] {n t : ℕ}
    {b₁ b₂ : Matrix (Fin n) (Fin n) R}
    (h₁ : b₁.IsUpperTriangular) (h₂ : b₂.IsUpperTriangular) (w : Equiv.Perm (Fin n))
    {p q : Fin n} {I J : Fin t → Fin n} (hI : ∀ a, q ≤ I a) (hJ : ∀ b, J b ≤ p) :
    (b₁ * permMatrix (A := R) n w * b₂).submatrix I J =
      (b₁ * permMatrix (A := R) n w).submatrix I id *
        Matrix.diagonal (fun j => if j ≤ p ∧ q ≤ w j then (1 : R) else 0) *
          b₂.submatrix id J := by
  ext a c
  have hlhs : (b₁ * permMatrix (A := R) n w * b₂).submatrix I J a c =
      ∑ j, b₁ (I a) (w j) * b₂ j (J c) := by
    rw [Matrix.submatrix_apply, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_permMatrix_apply]
  have hrhs : ((b₁ * permMatrix (A := R) n w).submatrix I id *
      Matrix.diagonal (fun j => if j ≤ p ∧ q ≤ w j then (1 : R) else 0) *
        b₂.submatrix id J) a c =
      ∑ j, b₁ (I a) (w j) * (if j ≤ p ∧ q ≤ w j then (1 : R) else 0) * b₂ j (J c) := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mul_diagonal, Matrix.submatrix_apply, Matrix.submatrix_apply,
      mul_permMatrix_apply]
    rfl
  rw [hlhs, hrhs]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hjp : j ≤ p
  · by_cases hq : q ≤ w j
    · simp only [hjp, hq, and_self, ite_true, mul_one]
    · have hz : b₁ (I a) (w j) = 0 := h₁ (lt_of_lt_of_le (lt_of_not_ge hq) (hI a))
      simp only [hz, zero_mul]
  · have hz : b₂ j (J c) = 0 := h₂ (lt_of_le_of_lt (hJ c) (lt_of_not_ge hjp))
    simp only [hz, mul_zero]

/-- Oversized southwest minors vanish on every upper-permutation-upper product. -/
theorem det_submatrix_upper_perm_upper_eq_zero {R : Type u} [CommRing R] {n : ℕ}
    {b₁ b₂ : Matrix (Fin n) (Fin n) R}
    (h₁ : b₁.IsUpperTriangular) (h₂ : b₂.IsUpperTriangular) (w : Equiv.Perm (Fin n))
    {p q : Fin n} {I J : Fin (FinPermutation.bruhatRank w p q + 1) → Fin n}
    (hI : ∀ a, q ≤ I a) (hJ : ∀ b, J b ≤ p) :
    ((b₁ * permMatrix (A := R) n w * b₂).submatrix I J).det = 0 := by
  rw [submatrix_upper_perm_upper h₁ h₂ w hI hJ]
  let S := Finset.univ.filter fun j : Fin n => j ≤ p ∧ q ≤ w j
  have hmask : (fun j => if j ≤ p ∧ q ≤ w j then (1 : R) else 0) =
      fun j => if j ∈ S then (1 : R) else 0 := by
    funext j
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hmask]
  apply Matrix.det_masked_mul_eq_zero
  rw [Fintype.card_fin]
  change FinPermutation.bruhatRank w p q < FinPermutation.bruhatRank w p q + 1
  exact Nat.lt_succ_self _

/-- The southwest rank minors belong to the universal double-Borel orbit kernel. -/
theorem coordinateMinor_mem_schubertOrbitIdeal (R : Type u) [CommRing R] {n : ℕ}
    (w : Equiv.Perm (Fin n)) {p q : Fin n}
    {I J : Fin (FinPermutation.bruhatRank w p q + 1) → Fin n}
    (hI : ∀ a, q ≤ I a) (hJ : ∀ b, J b ≤ p) :
    coordinateMinor R n I J ∈ schubertOrbitIdeal R n w := by
  rw [schubertOrbitIdeal, RingHom.mem_ker]
  change glPointOfMatrix R (schubertOrbitMatrix R n w) _ (coordinateMinor R n I J) = 0
  rw [coordinateMinor_eval, schubertOrbitMatrix]
  apply det_submatrix_upper_perm_upper_eq_zero _ _ w hI hJ
  · exact blockTriangular_map (borelMatrix_blockTriangular R n) (pairInl R n).toRingHom
  · exact blockTriangular_map (borelMatrix_blockTriangular R n) (pairInr R n).toRingHom

/-- The same minors belong to the pullback ideal of the Schubert orbit closure. -/
theorem schubertPreimageIdeal.coordinateMinor_mem (K : Type u) [Field K] {n : ℕ}
    (w : Equiv.Perm (Fin n)) {p q : Fin n}
    {I J : Fin (FinPermutation.bruhatRank w p q + 1) → Fin n}
    (hI : ∀ a, q ≤ I a) (hJ : ∀ b, J b ≤ p) :
    coordinateMinor K n I J ∈ preimageIdeal K n (schubertVariety K n w) := by
  rw [schubertVariety.preimageIdeal]
  exact coordinateMinor_mem_schubertOrbitIdeal K w hI hJ

end SchubertIntersections
