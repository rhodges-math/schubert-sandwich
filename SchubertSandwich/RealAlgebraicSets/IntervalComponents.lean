import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Compact

/-! # Lengths of components of finite unions of compact intervals -/

namespace RealAlgebraicSets

open MeasureTheory Set
open scoped BigOperators Classical

/-- Every component of a finite union of compact intervals is a compact interval.
Its length is bounded by the sum of the lengths of the intervals it contains. -/
theorem finiteUnion_interval_component {ι : Type*} [Fintype ι] (a b : ι → ℝ)
    (hab : ∀ i, a i ≤ b i) {x : ℝ} (hx : x ∈ ⋃ i, Icc (a i) (b i)) :
    let J := ⋃ i, Icc (a i) (b i)
    let C := connectedComponentIn J x
    ∃ l r : ℝ, l ≤ r ∧ C = Icc l r ∧
      r - l ≤ ∑ i : {i // Icc (a i) (b i) ⊆ C}, (b i - a i) := by
  classical
  let J := ⋃ i, Icc (a i) (b i)
  let C := connectedComponentIn J x
  let S := {i // Icc (a i) (b i) ⊆ C}
  change ∃ l r : ℝ, l ≤ r ∧ C = Icc l r ∧ r - l ≤ ∑ i : S, (b i - a i)
  have hJ : IsCompact J := isCompact_iUnion fun _ => isCompact_Icc
  have hC : IsCompact C := by
    let : CompactSpace J := isCompact_iff_compactSpace.mp hJ
    change IsCompact (connectedComponentIn J x)
    rw [connectedComponentIn_eq_image hx]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have hconn : IsConnected C := isConnected_connectedComponentIn_iff.mpr hx
  let l := sInf C
  let r := sSup C
  have hCeq : C = Icc l r := eq_Icc_of_connected_compact hconn hC
  have hlr : l ≤ r :=
    nonempty_Icc.mp (hCeq ▸ hconn.nonempty)
  have hcover : C ⊆ ⋃ i : S, Icc (a i) (b i) := by
    intro y hy
    have hyJ := connectedComponentIn_subset J x hy
    obtain ⟨i, hi⟩ := mem_iUnion.mp hyJ
    have hsub : Icc (a i) (b i) ⊆ C := by
      have hI : Icc (a i) (b i) ⊆ J := subset_iUnion (fun j => Icc (a j) (b j)) i
      have hcomp := isPreconnected_Icc.subset_connectedComponentIn hi hI
      have heq : C = connectedComponentIn J y := connectedComponentIn_eq hy
      rwa [← heq] at hcomp
    exact mem_iUnion.mpr ⟨⟨i, hsub⟩, hi⟩
  refine ⟨l, r, hlr, hCeq, ?_⟩
  have h :=
    (measure_mono (μ := volume) hcover).trans
      (measure_iUnion_le (μ := volume) fun i : S => Icc (a i) (b i))
  have hvol : volume C = ENNReal.ofReal (r - l) :=
    (congrArg volume hCeq).trans Real.volume_Icc
  rw [hvol, tsum_fintype] at h
  simp_rw [Real.volume_Icc] at h
  have hnonneg (i : S) : 0 ≤ b i - a i := sub_nonneg.mpr (hab i)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hnonneg i)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ => hnonneg i)).mp h

end RealAlgebraicSets
