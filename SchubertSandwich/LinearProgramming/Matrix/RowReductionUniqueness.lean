import SchubertSandwich.LinearProgramming.Matrix.RowReductionRelations

/-!
# Uniqueness of the first-free relation

Before the first dependent column, the columns of the transposed matrix are independent.
Consequently a kernel vector with the first free coordinate one and all later coordinates
zero is unique. This characterizes the first-free solution produced by reduced row echelon form.
-/

open Matrix
open scoped BigOperators

namespace LinearProgramming

private theorem prefix_vecMul_eq_zero {d k n : ℕ}
    (M : Matrix (Fin d) (Fin n) ℚ) (v : Fin d → ℚ) (hk : k ≤ d)
    (hsupport : ∀ i, k ≤ i.val → v i = 0) (hkernel : v ᵥ* M = 0) :
    (fun i : Fin k => v (i.castLE hk)) ᵥ* M.submatrix (Fin.castLE hk) id = 0 := by
  ext j
  let f : ℕ → ℚ := fun i => if hi : i < d then v ⟨i, hi⟩ * M ⟨i, hi⟩ j else 0
  have hleft : (∑ i : Fin k, v (i.castLE hk) * M (i.castLE hk) j) =
      ∑ i ∈ Finset.range k, f i := by
    rw [← Fin.sum_univ_eq_sum_range f k]
    apply Finset.sum_congr rfl
    intro i _
    simp only [f, dite_eq_left (lt_of_lt_of_le i.isLt hk)]
    have hi : i.castLE hk = (⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : Fin d) := Fin.ext rfl
    rw [hi]
  have hright : (∑ i ∈ Finset.range d, f i) = 0 := by
    rw [← Fin.sum_univ_eq_sum_range f d]
    have hsum : (∑ i : Fin d, f i) = ∑ i : Fin d, v i * M i j := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [f, dite_eq_left i.isLt]
    rw [hsum]
    exact congrFun hkernel j
  have hsub := Finset.sum_subset (Finset.range_mono hk) (f := f) (fun i hid hik => by
    have hid' : i < d := Finset.mem_range.mp hid
    have hik' : k ≤ i := by simp only [Finset.mem_range] at hik; omega
    simp only [f, dite_eq_left hid', hsupport ⟨i, hid'⟩ hik', zero_mul])
  change (∑ i : Fin k, v (i.castLE hk) * M (i.castLE hk) j) = 0
  rw [hleft, hsub, hright]

/-- The first-free kernel relation is the unique relation with that normalization. -/
theorem firstFreeVector_unique {B : ℕ → ℕ → ℚ} {d : ℕ} (hd : 0 < d)
    (hdet : (Matrix.of fun i j : Fin d => B i j).det = 0) (v : Fin d → ℚ)
    (hkernel : v ᵥ* (Matrix.of fun i j : Fin d => B i j) = 0)
    (hfirst : v ⟨firstDependentRow B d, firstDependentRow_lt_of_det_eq_zero hd hdet⟩ = 1)
    (hafter : ∀ i, firstDependentRow B d < i.val → v i = 0) :
    v = firstFreeVector B d := by
  let k := firstDependentRow B d
  have hfree : k < d := firstDependentRow_lt_of_det_eq_zero hd hdet
  let M := Matrix.of fun i j : Fin d => B i j
  let w := v - firstFreeVector B d
  have hwker : w ᵥ* M = 0 := by
    rw [show w = v - firstFreeVector B d from rfl, Matrix.sub_vecMul, hkernel,
      firstFreeVector_vecMul_eq_zero hd hdet, sub_self]
  have hsupport : ∀ i, k ≤ i.val → w i = 0 := by
    intro i hki
    by_cases hi : k < i.val
    · simp only [w, Pi.sub_apply, hafter i hi, firstFreeVector_eq_zero_of_lt hi, sub_self]
    · have hiv : i.val = k := by omega
      have hi' : i = ⟨k, hfree⟩ := Fin.ext hiv
      rw [hi']
      change v ⟨k, hfree⟩ - firstFreeVector B d ⟨k, hfree⟩ = 0
      have hfirst' : v ⟨k, hfree⟩ = 1 := hfirst
      have hcanonical : firstFreeVector B d ⟨k, hfree⟩ = 1 := firstFreeVector_first hfree
      rw [hfirst', hcanonical, sub_self]
  let P := M.submatrix (Fin.castLE hfree.le) id
  let x : Fin k → ℚ := fun i => w (i.castLE hfree.le)
  have hxker : x ᵥ* P = 0 := prefix_vecMul_eq_zero M w hfree.le hsupport hwker
  have hG : (P * Pᵀ).det ≠ 0 := by
    have heq : P * Pᵀ = Matrix.of fun a b : Fin k => gram B d a b := by
      ext a b
      rfl
    rw [heq]
    exact firstDependentRow_prefix_ne_zero B d le_rfl
  have hxGram : x ᵥ* (P * Pᵀ) = 0 := by
    rw [← Matrix.vecMul_vecMul, hxker, Matrix.zero_vecMul]
  have hinj : Function.Injective (P * Pᵀ).vecMul :=
    Matrix.vecMul_injective_iff_isUnit.mpr
      ((P * Pᵀ).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hG))
  have hxzero : x = 0 := hinj (by simpa only [Matrix.zero_vecMul] using hxGram)
  have hwzero : w = 0 := by
    funext i
    by_cases hi : i.val < k
    · have hcast : (⟨i.val, hi⟩ : Fin k).castLE hfree.le = i := Fin.ext rfl
      have hcoord := congrFun hxzero ⟨i.val, hi⟩
      simpa only [x, hcast, Pi.zero_apply] using hcoord
    · exact hsupport i (by omega)
  exact sub_eq_zero.mp hwzero

end LinearProgramming
