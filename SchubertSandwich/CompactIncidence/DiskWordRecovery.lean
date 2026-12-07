import SchubertSandwich.RationalRotations.PolarCoordinates
import SchubertSandwich.CompactIncidence.FlagRecovery
import SchubertSandwich.CompactIncidence.RotationFlagRatio
import SchubertSandwich.CompactIncidence.DiskWordInduction

/-! # Last-letter recovery for reduced disk words

The final flag determines the penultimate flag by its reference intersections.
Induction recovers the prefix, and the final column ratio recovers the last disk
coordinate. No affine word coordinate bijection is needed for uniqueness.
-/

noncomputable section

namespace CompactIncidence

open FlagVarieties SchubertIntersections Schubert.FinPermutation
open scoped Classical

/-- A reduced word's flag determines every nonzero open-disk coordinate by last-letter recovery. -/
theorem diskWordFlag_inj_by_recovery {n : ℕ} :
    ∀ (m : ℕ) (a : Fin m → Fin (n - 1)),
      (applyRightAdjacentWord (List.ofFn fun i => adjacentPositionOfIndex (a i))
        (Equiv.refl (Fin n))).length = m →
      Set.InjOn (diskWordFlag a) {z : Fin m → ℂ | ∀ i, z i ≠ 0 ∧ ‖z i‖ < 1} := by
  intro m
  induction m with
  | zero =>
    intro a _ z _ t _ _
    funext i
    exact Fin.elim0 i
  | succ m ih =>
    intro a hred z hz t ht heq
    let ap : Fin m → Fin (n - 1) := fun i => a i.castSucc
    let initialWord : List (AdjacentPosition n) :=
      List.ofFn fun i : Fin m => adjacentPositionOfIndex (ap i)
    let τ := applyRightAdjacentWord initialWord (Equiv.refl (Fin n))
    let last := a (Fin.last m)
    have hword : List.ofFn (fun i => adjacentPositionOfIndex (a i)) =
        initialWord ++ [adjacentPositionOfIndex last] := by
      simpa only [List.concat_eq_append] using
        (List.ofFn_succ' (fun i => adjacentPositionOfIndex (a i)))
    have hlistred : (applyRightAdjacentWord (initialWord ++ [adjacentPositionOfIndex last])
        (Equiv.refl (Fin n))).length = (initialWord ++ [adjacentPositionOfIndex last]).length := by
      rw [← hword, List.length_ofFn]
      exact hred
    obtain ⟨hp, ha⟩ := reduced_append_prefix_and_ascent initialWord
      (adjacentPositionOfIndex last) hlistred
    have hp' : τ.length = m := by simpa only [initialWord, List.length_ofFn] using hp
    let g := diskWordUnit ap (fun i => z i.castSucc)
    let h := diskWordUnit ap (fun i => t i.castSucc)
    have hg : matrixFlag g.val ((Matrix.isUnit_iff_isUnit_det _).mp g.isUnit) ∈
        Set.range (cellFlag (R := ℂ) τ) :=
      diskWordFlag_mem_cell ap (fun i => z i.castSucc) hp' (fun i => (hz i.castSucc).1)
    have hh : matrixFlag h.val ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit) ∈
        Set.range (cellFlag (R := ℂ) τ) :=
      diskWordFlag_mem_cell ap (fun i => t i.castSucc) hp' (fun i => (ht i.castSucc).1)
    have hfull : matrixFlag (g * diskRotationUnit last (z (Fin.last m))).val
        ((Matrix.isUnit_iff_isUnit_det _).mp (g * diskRotationUnit last (z (Fin.last m))).isUnit) =
      matrixFlag (h * diskRotationUnit last (t (Fin.last m))).val
        ((Matrix.isUnit_iff_isUnit_det _).mp
          (h * diskRotationUnit last (t (Fin.last m))).isUnit) := by
      exact (matrixFlag_congr' (diskWord_snoc a z).symm).trans
        (heq.trans (matrixFlag_congr' (diskWord_snoc a t)))
    have hpflags : diskWordFlag ap (fun i => z i.castSucc) =
        diskWordFlag ap (fun i => t i.castSucc) :=
      penultimateFlag_eq τ g h last ha hg hh _ _ hfull
    have hprefix := ih ap hp' (fun i => hz i.castSucc) (fun i => ht i.castSucc) hpflags
    have hgh : g = h := congrArg (diskWordUnit ap) hprefix
    have hlast := lastRotationFlag_injective g last (hz (Fin.last m)) (ht (Fin.last m))
      (by simpa only [← hgh] using hfull)
    funext i
    exact Fin.lastCases hlast (fun j => congrFun hprefix j) i

/-- Equality of reduced open-disk word flags recovers radii and angles normalized modulo one. -/
theorem diskWordFlag_polar_unique {n m : ℕ} (a : Fin m → Fin (n - 1))
    (hred : (applyRightAdjacentWord (List.ofFn fun i => adjacentPositionOfIndex (a i))
      (Equiv.refl (Fin n))).length = m) (r θ s φ : Fin m → ℝ)
    (hr : ∀ i, 0 < r i ∧ r i < 1 ∧ θ i ∈ Set.Ico 0 1)
    (hs : ∀ i, 0 < s i ∧ s i < 1 ∧ φ i ∈ Set.Ico 0 1)
    (heq : diskWordFlag a (fun i => (r i : ℂ) *
        Complex.exp (((2 * Real.pi * θ i : ℝ) : ℂ) * Complex.I)) =
      diskWordFlag a (fun i => (s i : ℂ) *
        Complex.exp (((2 * Real.pi * φ i : ℝ) : ℂ) * Complex.I))) :
    r = s ∧ θ = φ := by
  have hz : ∀ i, (r i : ℂ) *
      Complex.exp (((2 * Real.pi * θ i : ℝ) : ℂ) * Complex.I) ≠ 0 ∧
      ‖(r i : ℂ) * Complex.exp (((2 * Real.pi * θ i : ℝ) : ℂ) * Complex.I)‖ < 1 := by
    intro i
    constructor
    · apply norm_pos_iff.mp
      rw [RationalRotations.norm_polar_parameter (hr i).1.le]
      exact (hr i).1
    · rw [RationalRotations.norm_polar_parameter (hr i).1.le]
      exact (hr i).2.1
  have ht : ∀ i, (s i : ℂ) *
      Complex.exp (((2 * Real.pi * φ i : ℝ) : ℂ) * Complex.I) ≠ 0 ∧
      ‖(s i : ℂ) * Complex.exp (((2 * Real.pi * φ i : ℝ) : ℂ) * Complex.I)‖ < 1 := by
    intro i
    constructor
    · apply norm_pos_iff.mp
      rw [RationalRotations.norm_polar_parameter (hs i).1.le]
      exact (hs i).1
    · rw [RationalRotations.norm_polar_parameter (hs i).1.le]
      exact (hs i).2.1
  have hdisk := diskWordFlag_inj_by_recovery m a hred hz ht heq
  have hcoord (i : Fin m) : r i = s i ∧ θ i = φ i :=
    RationalRotations.polar_coordinates_unique (hr i).1 (hs i).1 (hr i).2.2 (hs i).2.2
      (congrFun hdisk i)
  exact ⟨funext fun i => (hcoord i).1, funext fun i => (hcoord i).2⟩

end CompactIncidence
