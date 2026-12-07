import SchubertSandwich.RationalRotations.Block
import SchubertSandwich.CompactIncidence.Frobenius
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Logic.Equiv.Set
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Lean.Elab.Tactic.Omega

/-!
# Inserting unitary blocks into coordinate matrices

A square matrix on selected coordinates acts as the identity on the remaining
coordinates. This construction preserves multiplication and the matrix adjoint.

## Main definitions

* `blockEmbed` inserts a matrix into selected coordinates.
* `diskRotation` inserts a two-dimensional disk rotation at adjacent coordinates.

## Main results

* `blockEmbed_mem_unitaryGroup` and `diskRotation_mem_unitaryGroup` preserve unitarity.
-/

noncomputable section

namespace CompactIncidence

open scoped Classical

universe u v

variable {ι : Type u} {κ : Type v} [Fintype ι] [DecidableEq κ]

/-- Selected coordinates followed by their complement enumerate the whole index type. -/
def blockIndexEquiv (e : ι ↪ κ) : (ι ⊕ {j : κ // j ∉ Set.range e}) ≃ κ :=
  ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl _)).trans
    (Equiv.Set.sumCompl (Set.range e))

/-- The inverse index equivalence sends a selected coordinate to the selected summand. -/
theorem blockIndexEquiv_symm_apply (e : ι ↪ κ) (i : ι) :
    (blockIndexEquiv e).symm (e i) = Sum.inl i := by
  apply (blockIndexEquiv e).symm_apply_eq.mpr
  rfl

/-- An unselected coordinate belongs to the complement summand of the inverse index map. -/
theorem blockIndexEquiv_symm_apply_compl (e : ι ↪ κ) {j : κ} (hj : j ∉ Set.range e) :
    (blockIndexEquiv e).symm j = Sum.inr ⟨j, hj⟩ := by
  apply (blockIndexEquiv e).symm_apply_eq.mpr
  rfl

/-- Insert a matrix into selected coordinates and use the identity on their complement. -/
def blockEmbed (e : ι ↪ κ) (M : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  Matrix.reindex (blockIndexEquiv e) (blockIndexEquiv e)
    (Matrix.fromBlocks M 0 0 1)

/-- Insert a matrix into selected coordinates, with zero entries on the complement. -/
def blockInsertion (e : ι ↪ κ) : Matrix ι ι ℂ →ₗ[ℝ] Matrix κ κ ℂ where
  toFun M := Matrix.reindex (blockIndexEquiv e) (blockIndexEquiv e)
    (Matrix.fromBlocks M 0 0 0)
  map_add' M N := by
    ext i j
    cases hrow : (blockIndexEquiv e).symm i <;>
      cases hcol : (blockIndexEquiv e).symm j <;>
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks, hrow, hcol]
  map_smul' c M := by
    ext i j
    cases hrow : (blockIndexEquiv e).symm i <;>
      cases hcol : (blockIndexEquiv e).symm j <;>
      simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks, hrow, hcol]

/-- Identity-complement block embedding is an affine map with zero-fill linear part. -/
theorem blockEmbed_eq_insertion_add (e : ι ↪ κ) (M : Matrix ι ι ℂ) :
    blockEmbed e M = blockInsertion e M + blockEmbed e 0 := by
  ext i j
  cases hrow : (blockIndexEquiv e).symm i <;>
    cases hcol : (blockIndexEquiv e).symm j <;>
    simp [blockEmbed, blockInsertion, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.fromBlocks, hrow, hcol]

open scoped Matrix.Norms.Frobenius in
/-- Zero-fill block insertion preserves the Frobenius norm. -/
theorem norm_blockInsertion [Fintype κ] (e : ι ↪ κ) (M : Matrix ι ι ℂ) :
    ‖blockInsertion e M‖ = ‖M‖ := by
  classical
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
  congr 1
  let N : Matrix (ι ⊕ {j : κ // j ∉ Set.range e})
      (ι ⊕ {j : κ // j ∉ Set.range e}) ℂ := Matrix.fromBlocks M 0 0 0
  change (∑ i, ∑ j, ‖N ((blockIndexEquiv e).symm i)
    ((blockIndexEquiv e).symm j)‖ ^ (2 : ℝ)) = _
  rw [← (blockIndexEquiv e).sum_comp]
  simp only [Equiv.symm_apply_apply]
  have hinner (i) : (∑ j, ‖N i ((blockIndexEquiv e).symm j)‖ ^ (2 : ℝ)) =
      ∑ j, ‖N i j‖ ^ (2 : ℝ) := by
    rw [← (blockIndexEquiv e).sum_comp]
    simp only [Equiv.symm_apply_apply]
  simp only [hinner]
  dsimp only [N]
  simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, norm_zero,
    Real.zero_rpow two_ne_zero, Finset.sum_const_zero, add_zero]

open scoped Matrix.Norms.Frobenius in
/-- Zero-fill block insertion as a continuous real linear map. -/
def blockInsertionCLM [Fintype κ] (e : ι ↪ κ) :
    Matrix ι ι ℂ →L[ℝ] Matrix κ κ ℂ :=
  (blockInsertion e).mkContinuous 1 (by
    intro M
    rw [norm_blockInsertion]
    simp only [one_mul, le_refl])

open scoped Matrix.Norms.Frobenius in
/-- Inserting a coordinate block with its identity complement is smooth in Frobenius norm. -/
theorem contDiff_blockEmbed [Fintype κ] (e : ι ↪ κ) (k : WithTop ℕ∞) :
    ContDiff ℝ k (blockEmbed e) := by
  have hfun : blockEmbed e = fun M => blockInsertionCLM e M + blockEmbed e 0 := by
    funext M
    exact blockEmbed_eq_insertion_add e M
  rw [hfun]
  exact (blockInsertionCLM e).contDiff.add contDiff_const

/-- Inserting the identity gives the identity matrix. -/
theorem blockEmbed_one [DecidableEq ι] (e : ι ↪ κ) : blockEmbed e 1 = 1 := by
  classical
  simp only [blockEmbed, Matrix.fromBlocks_one, Matrix.reindex_apply,
    Matrix.submatrix_one_equiv]

/-- Block insertion preserves matrix multiplication. -/
theorem blockEmbed_mul [Fintype κ] (e : ι ↪ κ) (M N : Matrix ι ι ℂ) :
    blockEmbed e (M * N) = blockEmbed e M * blockEmbed e N := by
  classical
  simp only [blockEmbed, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
    zero_add, Matrix.one_mul]

/-- Block insertion preserves the matrix adjoint. -/
theorem blockEmbed_star (e : ι ↪ κ) (M : Matrix ι ι ℂ) :
    blockEmbed e (star M) = star (blockEmbed e M) := by
  classical
  simp only [blockEmbed, Matrix.reindex_apply, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_zero, Matrix.conjTranspose_one]

/-- The inserted block has the original entries at the selected coordinates. -/
theorem blockEmbed_apply (e : ι ↪ κ) (M : Matrix ι ι ℂ) (i j : ι) :
    blockEmbed e M (e i) (e j) = M i j := by
  classical
  simp only [blockEmbed, Matrix.reindex_apply, Matrix.submatrix_apply,
    blockIndexEquiv_symm_apply, Matrix.fromBlocks_apply₁₁]

/-- A selected row and an unselected column have zero block-embedding entry. -/
theorem blockEmbed_apply_selected_compl (e : ι ↪ κ) (M : Matrix ι ι ℂ)
    (i : ι) {j : κ} (hj : j ∉ Set.range e) : blockEmbed e M (e i) j = 0 := by
  simp only [blockEmbed, Matrix.reindex_apply, Matrix.submatrix_apply,
    blockIndexEquiv_symm_apply, blockIndexEquiv_symm_apply_compl e hj,
    Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]

/-- An unselected row and a selected column have zero block-embedding entry. -/
theorem blockEmbed_apply_compl_selected (e : ι ↪ κ) (M : Matrix ι ι ℂ)
    {i : κ} (hi : i ∉ Set.range e) (j : ι) : blockEmbed e M i (e j) = 0 := by
  simp only [blockEmbed, Matrix.reindex_apply, Matrix.submatrix_apply,
    blockIndexEquiv_symm_apply_compl e hi, blockIndexEquiv_symm_apply,
    Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]

/-- Two unselected coordinates carry the identity matrix entry. -/
theorem blockEmbed_apply_compl (e : ι ↪ κ) (M : Matrix ι ι ℂ)
    {i j : κ} (hi : i ∉ Set.range e) (hj : j ∉ Set.range e) :
    blockEmbed e M i j = if i = j then 1 else 0 := by
  simp only [blockEmbed, Matrix.reindex_apply, Matrix.submatrix_apply,
    blockIndexEquiv_symm_apply_compl e hi, blockIndexEquiv_symm_apply_compl e hj,
    Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Subtype.mk.injEq]

/-- Any row outside the selected coordinates is an unchanged identity row. -/
theorem blockEmbed_apply_not_mem_left (e : ι ↪ κ) (M : Matrix ι ι ℂ)
    {i : κ} (hi : i ∉ Set.range e) (j : κ) :
    blockEmbed e M i j = if i = j then 1 else 0 := by
  by_cases hj : j ∈ Set.range e
  · obtain ⟨k, rfl⟩ := hj
    have hne : i ≠ e k := fun h => hi ⟨k, h.symm⟩
    rw [blockEmbed_apply_compl_selected e M hi k, ite_eq_right hne]
  · exact blockEmbed_apply_compl e M hi hj

/-- Any column outside the selected coordinates is an unchanged identity column. -/
theorem blockEmbed_apply_not_mem_right (e : ι ↪ κ) (M : Matrix ι ι ℂ)
    (i : κ) {j : κ} (hj : j ∉ Set.range e) :
    blockEmbed e M i j = if i = j then 1 else 0 := by
  by_cases hi : i ∈ Set.range e
  · obtain ⟨k, rfl⟩ := hi
    have hne : e k ≠ j := fun h => hj ⟨k, h⟩
    rw [blockEmbed_apply_selected_compl e M k hj, ite_eq_right hne]
  · exact blockEmbed_apply_compl e M hi hj

/-- Inserting an elementary transvection transports its two coordinate labels. -/
theorem blockEmbed_transvection [DecidableEq ι] (e : ι ↪ κ)
    (i j : ι) (t : ℂ) :
    blockEmbed e (Matrix.transvection i j t) = Matrix.transvection (e i) (e j) t := by
  ext p q
  by_cases hp : p ∈ Set.range e
  · obtain ⟨r, rfl⟩ := hp
    by_cases hq : q ∈ Set.range e
    · obtain ⟨s, rfl⟩ := hq
      rw [blockEmbed_apply]
      simp [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single,
        e.injective.eq_iff]
    · have hne : e r ≠ q := fun h => hq ⟨r, h⟩
      have hjq : e j ≠ q := fun h => hq ⟨j, h⟩
      rw [blockEmbed_apply_selected_compl e _ r hq]
      simp [Matrix.transvection, Matrix.add_apply, Matrix.single, hne, hjq]
  · have hpi : p ≠ e i := fun h => hp ⟨i, h.symm⟩
    rw [blockEmbed_apply_not_mem_left e _ hp q]
    simp [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single, hpi.symm]

/-- Inserting a unitary matrix gives a unitary matrix. -/
theorem blockEmbed_mem_unitaryGroup [Fintype κ] [DecidableEq ι]
    (e : ι ↪ κ) {M : Matrix ι ι ℂ}
    (hM : M ∈ Matrix.unitaryGroup ι ℂ) :
    blockEmbed e M ∈ Matrix.unitaryGroup κ ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hM ⊢
  rw [← blockEmbed_star, ← blockEmbed_mul, hM, blockEmbed_one]

/-- The two coordinates beginning at an adjacent position. -/
def adjacentEmbedding {n : ℕ} (a : Fin (n - 1)) : Fin 2 ↪ Fin n where
  toFun i := ⟨a.val + i.val, by omega⟩
  inj' := by
    intro i j h
    apply Fin.ext
    have hval := congrArg Fin.val h
    change a.val + i.val = a.val + j.val at hval
    omega

/-- The selected adjacent coordinates are precisely the active position and its successor. -/
theorem adjacentEmbedding_mem_range_iff {n : ℕ} (a : Fin (n - 1)) (i : Fin n) :
    i ∈ Set.range (adjacentEmbedding a) ↔ i.val = a.val ∨ i.val = a.val + 1 := by
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j
    · left
      change a.val + 0 = a.val
      omega
    · right
      rfl
  · rintro (h | h)
    · refine ⟨0, Fin.ext ?_⟩
      change a.val + 0 = i.val
      omega
    · refine ⟨1, Fin.ext ?_⟩
      change a.val + 1 = i.val
      omega

/-- A selected adjacent coordinate is recovered from its two-case local index. -/
theorem adjacentEmbedding_localIndex {n : ℕ} (a : Fin (n - 1)) (i : Fin n)
    (hi : i.val = a.val ∨ i.val = a.val + 1) :
    adjacentEmbedding a (if i.val = a.val then (0 : Fin 2) else 1) = i := by
  split_ifs with h
  · apply Fin.ext
    change a.val + 0 = i.val
    omega
  · apply Fin.ext
    change a.val + 1 = i.val
    omega

/-- Every entry of an adjacent block is its local entry or its identity-complement entry. -/
theorem blockEmbed_adjacent_apply {n : ℕ} (a : Fin (n - 1))
    (M : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin n) :
    blockEmbed (adjacentEmbedding a) M i j =
      if (i.val = a.val ∨ i.val = a.val + 1) ∧ (j.val = a.val ∨ j.val = a.val + 1) then
        M (if i.val = a.val then 0 else 1) (if j.val = a.val then 0 else 1)
      else if i = j then 1 else 0 := by
  by_cases hi : i.val = a.val ∨ i.val = a.val + 1
  · by_cases hj : j.val = a.val ∨ j.val = a.val + 1
    · rw [ite_eq_left ⟨hi, hj⟩]
      have h := blockEmbed_apply (adjacentEmbedding a) M
        (if i.val = a.val then 0 else 1) (if j.val = a.val then 0 else 1)
      rwa [adjacentEmbedding_localIndex a i hi, adjacentEmbedding_localIndex a j hj] at h
    · rw [ite_eq_right (fun h => hj h.2)]
      exact blockEmbed_apply_not_mem_right _ _ i
        (fun h => hj ((adjacentEmbedding_mem_range_iff a j).1 h))
  · rw [ite_eq_right (fun h => hi h.1)]
    exact blockEmbed_apply_not_mem_left _ _
      (fun h => hi ((adjacentEmbedding_mem_range_iff a i).1 h)) j

/-- A unitary disk rotation acting on two adjacent coordinates. -/
def diskRotation {n : ℕ} (a : Fin (n - 1)) (z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  blockEmbed (adjacentEmbedding a) (RationalRotations.rotationBlock z)

/-- The first column of the active rotation block is its two homogeneous coordinates. -/
theorem diskRotation_firstColumn {n : ℕ} (a : Fin (n - 1)) (z : ℂ) :
    (fun i => diskRotation a z i (adjacentEmbedding a 0)) =
      RationalRotations.rotationBlock z 0 0 • Pi.single (adjacentEmbedding a 0) 1 +
        RationalRotations.rotationBlock z 1 0 • Pi.single (adjacentEmbedding a 1) 1 := by
  have h01 : adjacentEmbedding a 0 ≠ adjacentEmbedding a 1 :=
    (adjacentEmbedding a).injective.ne (by decide)
  ext i
  by_cases hi : i ∈ Set.range (adjacentEmbedding a)
  · obtain ⟨r, rfl⟩ := hi
    fin_cases r <;> rw [diskRotation, blockEmbed_apply] <;> simp [h01, h01.symm]
  · have h0 : adjacentEmbedding a 0 ≠ i := fun h => hi ⟨0, h⟩
    have h1 : adjacentEmbedding a 1 ≠ i := fun h => hi ⟨1, h⟩
    rw [diskRotation, blockEmbed_apply_compl_selected _ _ hi 0]
    simp [h0.symm, h1.symm]

/-- Every nonzero off-diagonal rotation entry lies inside its adjacent block. -/
theorem diskRotation_support {n : ℕ} (a : Fin (n - 1)) (z : ℂ) (i j : Fin n)
    (hentry : diskRotation a z i j ≠ 0) :
    i = j ∨ ((i.val = a.val ∨ i.val = a.val + 1) ∧
      (j.val = a.val ∨ j.val = a.val + 1)) := by
  by_cases hij : i = j
  · exact Or.inl hij
  right
  by_contra hblock
  rw [diskRotation, blockEmbed_adjacent_apply, ite_eq_right hblock, ite_eq_right hij] at hentry
  exact hentry rfl

/-- Every adjacent disk rotation is unitary. -/
theorem diskRotation_mem_unitaryGroup {n : ℕ} (a : Fin (n - 1)) (z : ℂ) :
    diskRotation a z ∈ Matrix.unitaryGroup (Fin n) ℂ :=
  blockEmbed_mem_unitaryGroup _ (RationalRotations.rotationBlock_mem_unitaryGroup z)

/-- The adjacent rotation at zero is the identity. -/
theorem diskRotation_zero {n : ℕ} (a : Fin (n - 1)) : diskRotation a 0 = 1 := by
  rw [diskRotation, RationalRotations.rotationBlock_zero, blockEmbed_one]

end CompactIncidence
