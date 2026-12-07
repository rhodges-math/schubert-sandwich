import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Fintype.Sigma

/-! # Permanent factorization over dependent square blocks -/

namespace Permanents

open Finset

private def sigmaFiberEquiv {κ : Type*} (α : κ → Type*) (k : κ) :
    α k ≃ {a : Sigma α // a.1 = k} where
  toFun i := ⟨⟨k, i⟩, rfl⟩
  invFun a := cast (congrArg α a.prop) a.val.2
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨j, i⟩, h⟩
    change j = k at h
    subst j
    rfl

private theorem exists_sigmaPerm_of_preserves {κ : Type*} {α : κ → Type*}
    (σ : Equiv.Perm (Sigma α)) (h : ∀ i, (σ i).1 = i.1) :
    ∃ family : ∀ k, Equiv.Perm (α k), Equiv.Perm.sigmaCongrRightHom α family = σ := by
  let restrict (k : κ) : Equiv.Perm {a : Sigma α // a.1 = k} :=
    Equiv.subtypeEquiv σ (fun a => by rw [h a])
  let family (k : κ) : Equiv.Perm (α k) :=
    (sigmaFiberEquiv α k).trans ((restrict k).trans (sigmaFiberEquiv α k).symm)
  refine ⟨family, ?_⟩
  apply Equiv.ext
  rintro ⟨k, i⟩
  exact congrArg Subtype.val ((sigmaFiberEquiv α k).apply_symm_apply
    (restrict k (sigmaFiberEquiv α k i)))

/-- The permanent of a block-diagonal matrix is the product of the permanents of its square
blocks, including blocks of different sizes and empty blocks. -/
theorem permanent_blockDiagonal' {κ R : Type*} {α : κ → Type*}
    [Fintype κ] [DecidableEq κ] [∀ k, Fintype (α k)] [∀ k, DecidableEq (α k)]
    [CommSemiring R] (M : ∀ k, Matrix (α k) (α k) R) :
    Matrix.permanent (Matrix.blockDiagonal' M) = ∏ k, Matrix.permanent (M k) := by
  classical
  let S := Finset.univ.filter (fun σ : Equiv.Perm (Sigma α) => ∀ i, (σ i).1 = i.1)
  let weight (σ : Equiv.Perm (Sigma α)) := ∏ i, Matrix.blockDiagonal' M (σ i) i
  have hzero (σ : Equiv.Perm (Sigma α)) (_ : σ ∈ Finset.univ) (hσ : σ ∉ S) :
      weight σ = 0 := by
    have hnot : ¬ ∀ i, (σ i).1 = i.1 := by
      simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hσ
    obtain ⟨⟨k, j⟩, hk⟩ := not_forall.mp hnot
    apply Finset.prod_eq_zero (Finset.mem_univ (⟨k, j⟩ : Sigma α))
    rcases heq : σ ⟨k, j⟩ with ⟨l, i⟩
    have hne : l ≠ k := fun he => hk (by simp only [heq, he])
    exact Matrix.blockDiagonal'_apply_ne M i j hne
  simp only [Matrix.permanent]
  rw [Fintype.prod_sum]
  change (∑ σ, weight σ) = _
  rw [← Finset.sum_subset (Finset.subset_univ S) hzero]
  refine (Finset.sum_bij (fun f _ => Equiv.Perm.sigmaCongrRightHom α f) ?_ ?_ ?_ ?_).symm
  · intro f _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => rfl⟩
  · intro f _ g _ heq
    exact Equiv.Perm.sigmaCongrRightHom_injective heq
  · intro σ hσ
    obtain ⟨f, hf⟩ := exists_sigmaPerm_of_preserves σ (Finset.mem_filter.mp hσ).2
    exact ⟨f, Finset.mem_univ _, hf⟩
  · intro f _
    dsimp only [weight]
    rw [Fintype.prod_sigma]
    simp only [Equiv.Perm.sigmaCongrRightHom_apply, Equiv.sigmaCongrRight_apply,
      Matrix.blockDiagonal'_apply_eq]

end Permanents
