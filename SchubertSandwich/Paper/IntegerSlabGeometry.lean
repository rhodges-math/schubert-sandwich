import SchubertSandwich.CubeCovers.Slab
import SchubertSandwich.LinearProgramming.Matrix.SlabBoxFP
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Clearing the exact slab-box inequalities -/

namespace Sandwich

open CubeCovers LinearProgramming Matrix

/-- Both rational slab-box inequalities can be tested at their integer denominators. -/
theorem mem_slabBox_iff_integer {d : ℕ} (B : ℕ → ℕ → ℤ) (L V T : ℕ → ℤ)
    (D N K R E : ℤ) (hD : 0 < D) (hN : 0 < N) (hK : 0 ≤ K) (hR : 0 ≤ R) (hE : 0 ≤ E) :
    let f : Fin d → ℝ := fun i => (V i : ℝ) / D
    let t : Fin d → ℝ := fun i => (T i : ℝ) / D
    let normal : Fin d → ℝ := fun i => (L i : ℝ) / N
    let A : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => (B i j : ℝ) / D
    let r : ℝ := (R : ℝ) / D
    let ε : ℝ := (E : ℝ) / D
    t ∈ slabBox f normal ((K : ℝ) * r + ε)
      (r * rowOneNorm (normal ᵥ* A) + ε * rowOneNorm normal) ↔
      slabBoxTest d D K R E B L (fun i => T i - V i) := by
  let f : Fin d → ℝ := fun i => (V i : ℝ) / D
  let t : Fin d → ℝ := fun i => (T i : ℝ) / D
  let normal : Fin d → ℝ := fun i => (L i : ℝ) / N
  let A : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j => (B i j : ℝ) / D
  let r : ℝ := (R : ℝ) / D
  let ε : ℝ := (E : ℝ) / D
  let X := fun i => T i - V i
  have hD' : (0 : ℝ) < (D : ℝ) := Int.cast_pos.mpr hD
  have hN' : (0 : ℝ) < (N : ℝ) := Int.cast_pos.mpr hN
  have hX (i : Fin d) : (t - f) i = (X i : ℝ) / D := by
    simp only [t, f, X, Pi.sub_apply, Int.cast_sub, sub_div]
  have hboxRadius : (K : ℝ) * r + ε = (((K * R + E : ℤ) : ℝ) / D) := by
    simp only [r, ε, Int.cast_add, Int.cast_mul, add_div, mul_div_assoc]
  have hbox : ‖t - f‖ ≤ (K : ℝ) * r + ε ↔ ∀ i < d, |X i| ≤ K * R + E := by
    have hK' : 0 ≤ (K : ℝ) := by exact_mod_cast hK
    have hR' : 0 ≤ (R : ℝ) := by exact_mod_cast hR
    have hE' : 0 ≤ (E : ℝ) := by exact_mod_cast hE
    have hnonneg : 0 ≤ (K : ℝ) * r + ε :=
      add_nonneg (mul_nonneg hK' (div_nonneg hR' hD'.le)) (div_nonneg hE' hD'.le)
    rw [pi_norm_le_iff_of_nonneg hnonneg, hboxRadius]
    have hcoord (i : Fin d) :
        ‖(t - f) i‖ ≤ (((K * R + E : ℤ) : ℝ) / D) ↔ |X i| ≤ K * R + E := by
      rw [Real.norm_eq_abs, hX, abs_div, abs_of_pos hD', div_le_div_iff_of_pos_right hD']
      norm_cast
    exact ⟨fun h i hi => (hcoord ⟨i, hi⟩).mp (h ⟨i, hi⟩),
      fun h i => (hcoord i).mpr (h i i.isLt)⟩
  have hdot : normal ⬝ᵥ (t - f) = (slabDot d L X : ℝ) / ((N : ℝ) * D) := by
    simp only [dotProduct, normal, hX, div_mul_div_comm, ← Finset.sum_div, slabDot,
      Int.cast_sum, Int.cast_mul]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun i => (L i : ℝ) * (X i : ℝ)) d
  have hrow (j : Fin d) :
      (normal ᵥ* A) j = (slabDot d L (fun i => B i j) : ℝ) / ((N : ℝ) * D) := by
    simp only [vecMul, dotProduct, A, normal, Matrix.of_apply, div_mul_div_comm,
      ← Finset.sum_div, slabDot, Int.cast_sum, Int.cast_mul]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun i => (L i : ℝ) * (B i j : ℝ)) d
  have hrowNorm :
      rowOneNorm (normal ᵥ* A) =
        (slabOneNorm d (fun j => slabDot d L (fun i => B i j)) : ℝ) / ((N : ℝ) * D) := by
    simp only [rowOneNorm, hrow, abs_div, abs_of_pos (mul_pos hN' hD'), ← Finset.sum_div,
      slabOneNorm, Int.cast_sum, Int.cast_abs]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun j => |(slabDot d L (fun i => B i j) : ℝ)|) d
  have hnormalNorm : rowOneNorm normal = (slabOneNorm d L : ℝ) / N := by
    simp only [rowOneNorm, normal, abs_div, abs_of_pos hN', ← Finset.sum_div, slabOneNorm,
      Int.cast_sum, Int.cast_abs]
    congr 1
    exact Fin.sum_univ_eq_sum_range (fun i => |(L i : ℝ)|) d
  have hslab :
      |normal ⬝ᵥ (t - f)| ≤ r * rowOneNorm (normal ᵥ* A) + ε * rowOneNorm normal ↔
        D * |slabDot d L X| ≤
          R * slabOneNorm d (fun j => slabDot d L (fun i => B i j)) + E * D * slabOneNorm d L := by
    rw [hdot, hrowNorm, hnormalNorm, abs_div, abs_of_pos (mul_pos hN' hD')]
    have hscale : 0 < (N : ℝ) * D * D := mul_pos (mul_pos hN' hD') hD'
    rw [← mul_le_mul_iff_left₀ hscale]
    have hleft : |(slabDot d L X : ℝ)| / ((N : ℝ) * D) * ((N : ℝ) * D * D) =
        (D : ℝ) * |(slabDot d L X : ℝ)| := by field_simp
    rw [hleft]
    have hright : (r * ((slabOneNorm d (fun j => slabDot d L (fun i => B i j)) : ℝ) /
          ((N : ℝ) * D)) + ε * ((slabOneNorm d L : ℝ) / N)) * ((N : ℝ) * D * D) =
        (R : ℝ) * (slabOneNorm d (fun j => slabDot d L (fun i => B i j)) : ℝ) +
          (E : ℝ) * D * (slabOneNorm d L : ℝ) := by
      dsimp only [r, ε]
      field_simp
    rw [hright]
    norm_cast
  exact and_congr hbox hslab

end Sandwich
