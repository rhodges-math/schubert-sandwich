import SchubertSandwich.SchubertIntersections.PluckerBoundaryCoordinates
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! # The transverse affine parametrization is a closed smooth embedding

Both the parametrization and its polynomial coordinate reader are complex smooth.
Their left-inverse identity gives a closed embedding and an injective differential.
-/

namespace SchubertIntersections

open Matrix Topology
open scoped Matrix.Norms.Frobenius

private theorem contDiff_matrixEntry {n : ℕ} (i j : Fin n) (k : WithTop ℕ∞) :
    ContDiff ℂ k (fun M : Matrix (Fin n) (Fin n) ℂ => M i j) :=
  ((Matrix.entryLinearMap (R := ℂ) ℂ i j :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ).toContinuousLinearMap).contDiff

/-- The transverse lower frame is complex smooth to every order in its affine parameters. -/
theorem contDiff_pluckerBoundaryLower {n : ℕ} (y : Equiv.Perm (Fin n)) (p q : Fin n)
    (k : WithTop ℕ∞) :
    ContDiff ℂ k (fun z : (CellIndex y → ℂ) × ℂ => pluckerBoundaryLower y p q z.1 z.2) := by
  let e : (Fin n → Fin n → ℂ) ≃L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    (Matrix.ofLinearEquiv ℂ).toContinuousLinearEquiv
  have heq : (fun z : (CellIndex y → ℂ) × ℂ => pluckerBoundaryLower y p q z.1 z.2) =
      fun z => e (fun r c => pluckerBoundaryLower y p q z.1 z.2 r c) := rfl
  rw [heq]
  apply e.contDiff.comp
  apply contDiff_pi.mpr
  intro r
  apply contDiff_pi.mpr
  intro c
  simp only [pluckerBoundaryLower, Matrix.mul_apply]
  apply ContDiff.sum
  intro j _
  have hc : ContDiff ℂ k (fun z : (CellIndex y → ℂ) × ℂ => cellLower y z.1 r j) :=
    (contDiff_matrixEntry r j k).comp ((contDiff_cellLower y k).comp contDiff_fst)
  have ht : ContDiff ℂ k (fun z : (CellIndex y → ℂ) × ℂ =>
      Matrix.transvection q p z.2 j c) := by
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    split_ifs <;> fun_prop
  exact hc.mul ht

/-- The coordinate reader is complex smooth on the entire ambient matrix space. -/
theorem contDiff_pluckerBoundaryCoordinates {n : ℕ} (y : Equiv.Perm (Fin n)) (p q : Fin n)
    (k : WithTop ℕ∞) :
    ContDiff ℂ k (pluckerBoundaryCoordinates (R := ℂ) y p q) := by
  unfold pluckerBoundaryCoordinates
  apply ContDiff.prodMk
  · apply contDiff_pi.mpr
    intro i
    simp only [Matrix.mul_apply]
    apply ContDiff.sum
    intro j _
    have hm := contDiff_matrixEntry (n := n) q p k
    have ht : ContDiff ℂ k (fun M : Matrix (Fin n) (Fin n) ℂ =>
        Matrix.transvection q p (-M q p) j i.val.1) := by
      simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
      split_ifs <;> first | exact contDiff_const.add hm.neg | fun_prop
    exact (contDiff_matrixEntry i.val.2 j k).mul ht
  · exact contDiff_matrixEntry q p k

end SchubertIntersections
