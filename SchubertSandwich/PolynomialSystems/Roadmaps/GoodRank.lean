import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.Positivity
import SchubertSandwich.PolynomialSystems.Roadmaps.CauchyRank

/-! # Rectangular matrices with nonsingular square minors -/

namespace PolynomialSystems

open Matrix

/-- Every square submatrix with distinct rows and columns is nonsingular. -/
def HasGoodRank {K ι κ : Type*} [Field K] (B : Matrix ι κ K) : Prop :=
  ∀ (n : ℕ) (row : Fin n ↪ ι) (col : Fin n ↪ κ),
    (B.submatrix row col).det ≠ 0

/-- Selecting distinct rows and columns preserves nonsingularity of all
square submatrices. -/
theorem HasGoodRank.submatrix {K ι κ ι' κ' : Type*} [Field K] {B : Matrix ι κ K}
    (hB : HasGoodRank B) (row : ι' ↪ ι) (col : κ' ↪ κ) :
    HasGoodRank (B.submatrix row col) := by
  intro n r c
  exact hB n (r.trans row) (c.trans col)

/-- Cauchy matrices have the good rank property. -/
theorem hasGoodRank_cauchy {K ι κ : Type*} [Field K] (a : ι → K) (b : κ → K)
    (ha : Function.Injective a) (hb : Function.Injective b) (hden : ∀ i j, a i + b j ≠ 0) :
    HasGoodRank (Matrix.of (fun i j => (a i + b j)⁻¹)) := by
  intro n row col h
  obtain ⟨v, hv, hz⟩ := exists_mulVec_eq_zero_iff.mpr h
  exact hv (eq_zero_of_cauchy_mulVec_eq_zero (a ∘ row) (b ∘ col) v
    (ha.comp row.injective) (hb.comp col.injective) (fun i j => hden (row i) (col j)) hz)

/-- A vector supported on at most as many columns as there are rows must
vanish if it is annihilated by a matrix with nonsingular square minors. -/
theorem eq_zero_of_goodRank_mulVec {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    {m k : ℕ} (B : Matrix (Fin m) (Fin k) K) (hB : HasGoodRank B)
    (s : Finset (Fin k)) (hsize : s.card ≤ m) (v : Fin k → A)
    (hs : ∀ j, j ∉ s → v j = 0)
    (hv : ∀ i : Fin m, ∑ j : Fin k, algebraMap K A (B i j) * v j = 0) : v = 0 := by
  classical
  let e : Fin s.card ≃ s :=
    (Equiv.cast (congrArg Fin (Fintype.card_coe s).symm)).trans (Fintype.equivFin s).symm
  let rows : Fin s.card ↪ Fin m := Fin.castLEEmb hsize
  let cols : Fin s.card ↪ Fin k := e.toEmbedding.trans (Function.Embedding.subtype _)
  let C := (algebraMap K A).mapMatrix (B.submatrix rows cols)
  let v' i := v (cols i)
  have hunit : IsUnit C.det := by
    change IsUnit ((algebraMap K A).mapMatrix (B.submatrix rows cols)).det
    rw [← RingHom.map_det]
    exact (isUnit_iff_ne_zero.mpr (hB _ rows cols)).map _
  have hm : C *ᵥ v' = 0 := by
    funext i
    simp only [C, v', Matrix.mulVec, dotProduct, RingHom.mapMatrix_apply,
      Pi.zero_apply]
    let a (j : Fin k) := algebraMap K A (B (rows i) j) * v j
    change (∑ j, a (cols j)) = 0
    calc
      _ = ∑ j : s, a j := Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = ∑ j ∈ s, a j := Finset.sum_coe_sort _ _
      _ = ∑ j, a j := Finset.sum_subset s.subset_univ (fun j _ hj => by simp [a, hs j hj])
      _ = 0 := hv (rows i)
  have hz : v' = 0 := by
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul C hunit, Matrix.one_mulVec,
      Matrix.mulVec_zero] using congrArg (fun u => C⁻¹ *ᵥ u) hm
  funext j
  by_cases hj : j ∈ s
  · let i := e.symm ⟨j, hj⟩
    have he : cols i = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hj⟩)
    simpa only [v', he, Pi.zero_apply] using congrFun hz i
  · exact hs j hj

end PolynomialSystems
