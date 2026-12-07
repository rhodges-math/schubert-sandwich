import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Full-size column minors and the left kernel -/
namespace PolynomialSystems

open Matrix Set

variable {K : Type*} [Field K]

/-- A linear functional on coordinate vectors is the sum against its
values on the unit coordinate vectors. -/
theorem linearFunctional_coordinates {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : (ι → K) →ₗ[K] K) (x : ι → K) :
    φ x = ∑ i, φ (Pi.single i 1) * x i := by
  have hx : (∑ i, x i • Pi.single i (1 : K)) = x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply, Pi.smul_apply]
  conv_lhs => rw [← hx]
  rw [map_sum]
  exact Finset.sum_congr rfl (fun i _ => by simp [mul_comm])

/-- If the columns fail to span the row-coordinate space, a nonzero row
vector annihilates them. -/
theorem exists_left_annihilator_of_span_ne_top {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) K) (hspan : Submodule.span K (range A.col) ≠ ⊤) :
    ∃ l : Fin m → K, l ≠ 0 ∧ ∀ j, ∑ i, l i * A i j = 0 := by
  classical
  obtain ⟨φ, hφ, hker⟩ :=
    (Submodule.span K (range A.col)).exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hspan)
  let l (i : Fin m) := φ (Pi.single i 1)
  have he (x : Fin m → K) : φ x = ∑ i, l i * x i := linearFunctional_coordinates φ x
  refine ⟨l, ?_, fun j => ?_⟩
  · intro hl
    apply hφ
    ext x
    simp [he, hl]
  · have hx : A.col j ∈ LinearMap.ker φ := hker (Submodule.subset_span (Set.mem_range_self j))
    rw [LinearMap.mem_ker, he] at hx
    exact hx

/-- The columns span the row-coordinate space only if some full-size
column minor has nonzero determinant. -/
theorem exists_column_minor_of_span_top {m k : ℕ}
    (A : Matrix (Fin m) (Fin k) K) (hspan : Submodule.span K (range A.col) = ⊤) :
    ∃ cols : Fin m → Fin k, (A.submatrix id cols).det ≠ 0 := by
  classical
  let W := Submodule.span K (range A.col)
  have hdim : Module.finrank K W = m := by
    change Module.finrank K (Submodule.span K (range A.col)) = m
    rw [hspan, finrank_top, Module.finrank_fin_fun]
  obtain ⟨v, hv, _, hli⟩ := Submodule.exists_fun_fin_finrank_span_eq K (range A.col)
  let e : Fin m ≃ Fin (Module.finrank K W) := Equiv.cast (congrArg Fin hdim.symm)
  have hi (i : Fin m) : v (e i) ∈ range A.col := hv (e i)
  choose cols hcols using hi
  refine ⟨cols, fun hz => ?_⟩
  obtain ⟨u, hu, huA⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  have hsum : ∑ j : Fin m, u j • v (e j) = 0 := by
    funext i
    have hcol (j : Fin m) : v (e j) i = A i (cols j) :=
      (congrFun (hcols j) i).symm
    change (∑ j : Fin m, u j • v (e j)) i = 0
    simpa only [Matrix.mulVec, dotProduct, submatrix_apply, id_eq, Pi.zero_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, hcol, mul_comm] using congrFun huA i
  apply hu
  funext i
  exact (linearIndependent_iff'.mp (hli.comp e e.injective)) Finset.univ u hsum i
    (Finset.mem_univ i)

/-- Vanishing full-size column minors are equivalent to a nontrivial
linear dependence among the rows. -/
theorem full_column_minors_zero_iff_left_kernel {m k : ℕ} (A : Matrix (Fin m) (Fin k) K) :
    (∀ cols : Fin m → Fin k, (A.submatrix id cols).det = 0) ↔
      ∃ l : Fin m → K, l ≠ 0 ∧ ∀ j, ∑ i, l i * A i j = 0 := by
  constructor
  · intro h
    apply exists_left_annihilator_of_span_ne_top A
    intro htop
    obtain ⟨cols, hcols⟩ := exists_column_minor_of_span_top A htop
    exact hcols (h cols)
  · rintro ⟨l, hl, hm⟩ cols
    apply Matrix.exists_vecMul_eq_zero_iff.mp
    refine ⟨l, hl, ?_⟩
    funext j
    simpa [Matrix.vecMul, dotProduct] using hm (cols j)

end PolynomialSystems
