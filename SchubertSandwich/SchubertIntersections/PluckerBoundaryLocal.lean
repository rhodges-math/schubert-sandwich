import SchubertSandwich.SchubertIntersections.PluckerBoundaryInverse
import SchubertSandwich.SchubertIntersections.SeparatedCovers
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # The transverse coordinates are local coordinates for a cover

The smooth inverse on the pivot-chart overlap gives an injective differential.
A Bruhat cover makes source and target dimensions equal. The inverse function theorem
then identifies neighborhoods in the punctured family and the open Bruhat cell.
-/

namespace SchubertIntersections

open FlagVarieties
open Schubert.FinPermutation (MonkStep)
open scoped Topology

/-- The transverse family has injective differential in the exchanged cell's coordinates. -/
theorem pluckerBoundaryCoords_injective_fderiv {n : ℕ}
    (y : Equiv.Perm (Fin n)) (p q : Fin n) (hpq : p < q) (hy : y p < y q)
    (z : (CellIndex y → ℂ) × ℂ) (ht : z.2 ≠ 0) :
    Function.Injective (fderiv ℂ (pluckerBoundaryCellCoordinates y p q) z) := by
  let f := pluckerBoundaryCellCoordinates y p q
  let g := pluckerBoundaryInverse y p q
  have hf : DifferentiableAt ℂ f z :=
    (contDiffAt_pluckerBoundaryCoords y p q hpq hy 1 z ht).differentiableAt (by simp)
  have hP : InBigCell y (cellFlag (y * Equiv.swap p q) (f z)) :=
    (cellFlag_pluckerBoundaryCellCoordinates y p q hpq hy z ht).symm ▸
      pluckerBoundaryFlag_inBigCell y p q hpq z.1 z.2
  have hg : DifferentiableAt ℂ g (f z) :=
    (contDiffAt_pluckerBoundaryInverse y p q 1 (f z) hP).differentiableAt (by simp)
  have heq : g ∘ f =ᶠ[𝓝 z] id := by
    have hs : ∀ᶠ a : (CellIndex y → ℂ) × ℂ in 𝓝 z, a.2 ≠ 0 :=
      (isOpen_ne_fun continuous_snd continuous_const).mem_nhds ht
    filter_upwards [hs] with a ha
    exact pluckerBoundaryInverse_leftInverse y p q hpq hy a ha
  have hd := fderiv_comp z hg hf
  rw [heq.fderiv_eq, fderiv_id] at hd
  have hleft : Function.LeftInverse (fderiv ℂ g (f z)) (fderiv ℂ f z) := by
    intro a
    have h := congrArg
      (fun L : ((CellIndex y → ℂ) × ℂ) →L[ℂ] ((CellIndex y → ℂ) × ℂ) => L a) hd
    change a = (fderiv ℂ g (f z)) ((fderiv ℂ f z) a) at h
    exact h.symm
  exact hleft.injective

/-- A Bruhat cover has exactly the dimension of the boundary cell plus its transverse parameter. -/
theorem pluckerBoundary_finrank {n : ℕ} (cut : Fin (n - 1))
    (y : Equiv.Perm (Fin n)) (p q : Fin n) (h : MonkStep cut y (p, q)) :
    Module.finrank ℂ ((CellIndex y → ℂ) × ℂ) =
      Module.finrank ℂ (CellIndex (y * Equiv.swap p q) → ℂ) := by
  simp only [Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Module.finrank_self, card_cellIndex]
  exact h.2.2.2.symm

/-- At a crossing Bruhat cover, the punctured transverse family maps neighborhoods onto
neighborhoods in the exchanged cell. -/
theorem pluckerBoundaryCellCoordinates_map_nhds {n : ℕ} (cut : Fin (n - 1))
    (y : Equiv.Perm (Fin n)) (p q : Fin n) (h : MonkStep cut y (p, q))
    (z : (CellIndex y → ℂ) × ℂ) (ht : z.2 ≠ 0) :
    Filter.map (pluckerBoundaryCellCoordinates y p q) (𝓝 z) =
      𝓝 (pluckerBoundaryCellCoordinates y p q z) := by
  let f := pluckerBoundaryCellCoordinates y p q
  have hi := pluckerBoundaryCoords_injective_fderiv y p q h.1 h.values_lt z ht
  let e : ((CellIndex y → ℂ) × ℂ) ≃L[ℂ] (CellIndex (y * Equiv.swap p q) → ℂ) :=
    (LinearMap.linearEquivOfInjective (fderiv ℂ f z).toLinearMap hi
      (pluckerBoundary_finrank cut y p q h)).toContinuousLinearEquiv
  have he : (e : ((CellIndex y → ℂ) × ℂ) →L[ℂ]
      (CellIndex (y * Equiv.swap p q) → ℂ)) = fderiv ℂ f z := by
    apply ContinuousLinearMap.ext
    intro a
    rfl
  have hs : HasStrictFDerivAt f
      (e : ((CellIndex y → ℂ) × ℂ) →L[ℂ] (CellIndex (y * Equiv.swap p q) → ℂ)) z := by
    rw [he]
    have hc : ContDiffAt ℂ 1 f z :=
      contDiffAt_pluckerBoundaryCoords y p q h.1 h.values_lt 1 z ht
    exact hc.hasStrictFDerivAt (by simp)
  exact hs.map_nhds_eq_of_equiv

end SchubertIntersections
