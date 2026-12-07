import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # Gluing compatible local translates

A measure on an open identity neighborhood that respects left translations
on overlaps extends to a left-invariant measure. Countably many left
translates cover a separable group, and their disjointification defines the
measure.
-/

noncomputable section

namespace CompactIncidence

open Set MeasureTheory MeasureTheory.Measure TopologicalSpace Filter
open scoped Topology ENNReal Function

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SeparableSpace G]

private def leftChartSet (g : G) (V : Set G) := (fun x : G => g⁻¹ * x) ⁻¹' V

omit [MeasurableSpace G] [BorelSpace G] [SeparableSpace G] in
private theorem isOpen_leftChartSet (g : G) {V : Set G} (hV : IsOpen V) :
    IsOpen (leftChartSet g V) :=
  hV.preimage (continuous_const.mul continuous_id)

omit [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [SeparableSpace G] in
private theorem preimage_leftChartSet (g h : G) (V : Set G) :
    (fun x : G => g * x) ⁻¹' leftChartSet h V = leftChartSet (g⁻¹ * h) V := by
  ext x
  simp only [leftChartSet, mem_preimage, mul_inv_rev, inv_inv, mul_assoc]

omit [MeasurableSpace G] [BorelSpace G] in
private theorem iUnion_leftChartSet_eq_univ {V : Set G} (hV : IsOpen V) (hOne : 1 ∈ V) :
    ⋃ j : ℕ, leftChartSet (denseSeq G j) V = univ := by
  apply eq_univ_of_forall
  intro x
  let U := {g : G | g⁻¹ * x ∈ V}
  have hU : IsOpen U := hV.preimage (continuous_inv.mul continuous_const)
  have hx : x ∈ U := by simpa only [U, mem_ofPred_eq, inv_mul_cancel] using hOne
  have hDense : Dense (range (denseSeq G)) := denseRange_denseSeq G
  obtain ⟨g, ⟨j, rfl⟩, hg⟩ := hDense.exists_mem_open hU ⟨x, hx⟩
  exact mem_iUnion.mpr ⟨j, hg⟩

private def leftChartPieces (V : Set G) : ℕ → Set G :=
  disjointed fun j => leftChartSet (denseSeq G j) V

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
private theorem leftChartPieces_sub (V : Set G) (j : ℕ) :
    leftChartPieces V j ⊆ leftChartSet (denseSeq G j) V :=
  disjointed_le _ _

private theorem leftChartPieces_measurable {V : Set G} (hV : IsOpen V) (j : ℕ) :
    MeasurableSet (leftChartPieces V j) :=
  MeasurableSet.disjointed (fun j => (isOpen_leftChartSet (denseSeq G j) hV).measurableSet) j

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
private theorem leftChartPieces_disjoint (V : Set G) : Pairwise (Disjoint on leftChartPieces V) :=
  disjoint_disjointed _

omit [MeasurableSpace G] [BorelSpace G] in
private theorem iUnion_leftChartPieces_eq_univ {V : Set G} (hV : IsOpen V) (hOne : 1 ∈ V) :
    ⋃ j, leftChartPieces V j = univ := by
  unfold leftChartPieces
  rw [iUnion_disjointed, iUnion_leftChartSet_eq_univ hV hOne]

/-- Glue the translated chart measures on disjoint pieces of a countable cover. -/
def gluedLeftMeasure (m : Measure G) (V : Set G) : Measure G :=
  Measure.sum fun j : ℕ =>
    (Measure.map (fun x : G => denseSeq G j * x) m).restrict (leftChartPieces V j)

omit [SeparableSpace G] in
private theorem map_left_mul_apply (m : Measure G) (g : G) {S : Set G}
    (hS : MeasurableSet S) :
    (Measure.map (fun x : G => g * x) m) S = m ((fun x : G => g * x) ⁻¹' S) :=
  map_apply (continuous_const.mul continuous_id).measurable hS

omit [SeparableSpace G] in
private theorem overlap_left_chart_measures (m : Measure G) (V : Set G)
    (hlocal : ∀ (g : G) (U : Set G), MeasurableSet U → U ⊆ V →
      ((fun x : G => g * x) '' U) ⊆ V → m ((fun x : G => g * x) '' U) = m U)
    (g h : G) {S : Set G} (hS : MeasurableSet S)
    (hg : S ⊆ leftChartSet g V) (hh : S ⊆ leftChartSet h V) :
    (Measure.map (fun x : G => g * x) m) S = (Measure.map (fun x : G => h * x) m) S := by
  rw [map_left_mul_apply m g hS, map_left_mul_apply m h hS]
  let U := (fun x : G => g * x) ⁻¹' S
  have hU : MeasurableSet U := hS.preimage (continuous_const.mul continuous_id).measurable
  have hUV : U ⊆ V := by
    intro x hx
    have hx' := hg hx
    change g⁻¹ * (g * x) ∈ V at hx'
    rwa [inv_mul_cancel_left] at hx'
  have hpre : (fun x : G => (h⁻¹ * g) * x) '' U = (fun x : G => h * x) ⁻¹' S := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      change h * ((h⁻¹ * g) * u) ∈ S
      rw [mul_assoc, mul_inv_cancel_left]
      exact hu
    · intro hx
      refine ⟨g⁻¹ * (h * x), ?_, ?_⟩
      · change g * (g⁻¹ * (h * x)) ∈ S
        rwa [mul_inv_cancel_left]
      · change (h⁻¹ * g) * (g⁻¹ * (h * x)) = x
        rw [mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left]
  have hV' : (fun x : G => (h⁻¹ * g) * x) '' U ⊆ V := by
    rw [hpre]
    intro x hx
    have hx' := hh hx
    change h⁻¹ * (h * x) ∈ V at hx'
    rwa [inv_mul_cancel_left] at hx'
  have hm := hlocal (h⁻¹ * g) U hU hUV hV'
  rw [hpre] at hm
  exact hm.symm

/-- On any translated chart the glued measure is that translated local measure. -/
theorem gluedLeftMeasure_apply (m : Measure G) {V : Set G} (hV : IsOpen V) (hOne : 1 ∈ V)
    (hlocal : ∀ (g : G) (U : Set G), MeasurableSet U → U ⊆ V →
      ((fun x : G => g * x) '' U) ⊆ V → m ((fun x : G => g * x) '' U) = m U)
    (g : G) {S : Set G} (hS : MeasurableSet S)
    (hsub : S ⊆ (fun x : G => g⁻¹ * x) ⁻¹' V) :
    gluedLeftMeasure m V S = m ((fun x : G => g * x) ⁻¹' S) := by
  let C := leftChartPieces V
  let f := fun x : G => g * x
  have hpart (j : ℕ) : MeasurableSet (S ∩ C j) :=
    hS.inter (leftChartPieces_measurable hV j)
  have hdisj : Pairwise (Disjoint on fun j => S ∩ C j) := by
    intro i j hij
    exact (leftChartPieces_disjoint V hij).mono inter_subset_right inter_subset_right
  have hcover : ⋃ j, S ∩ C j = S := by
    rw [← inter_iUnion, iUnion_leftChartPieces_eq_univ hV hOne, inter_univ]
  have heq (j : ℕ) :
      (Measure.map (fun x : G => denseSeq G j * x) m) (S ∩ C j) =
        (Measure.map f m) (S ∩ C j) :=
    overlap_left_chart_measures m V hlocal (denseSeq G j) g (hpart j)
      (inter_subset_right.trans (leftChartPieces_sub V j)) (inter_subset_left.trans hsub)
  calc
    gluedLeftMeasure m V S = ∑' j, (Measure.map f m) (S ∩ C j) := by
      unfold gluedLeftMeasure
      rw [Measure.sum_apply _ hS]
      exact tsum_congr fun j => (restrict_apply hS).trans (heq j)
    _ = _ := by
      rw [← measure_iUnion hdisj hpart, hcover, map_left_mul_apply m g hS]

/-- The glued measure is invariant under left translation on the whole group. -/
theorem gluedLeftMeasure_leftInvariant (m : Measure G) {V : Set G} (hV : IsOpen V) (hOne : 1 ∈ V)
    (hlocal : ∀ (g : G) (U : Set G), MeasurableSet U → U ⊆ V →
      ((fun x : G => g * x) '' U) ⊆ V → m ((fun x : G => g * x) '' U) = m U) :
    IsMulLeftInvariant (gluedLeftMeasure m V) := by
  constructor
  intro g
  apply Measure.ext
  intro S hS
  let C := leftChartPieces V
  let f := fun x : G => g * x
  have hpre : Measurable f := (continuous_const.mul continuous_id).measurable
  have hpart (j : ℕ) : MeasurableSet (S ∩ C j) :=
    hS.inter (leftChartPieces_measurable hV j)
  have hdisj : Pairwise (Disjoint on fun j => S ∩ C j) := by
    intro i j hij
    exact (leftChartPieces_disjoint V hij).mono inter_subset_right inter_subset_right
  have hcover : ⋃ j, S ∩ C j = S := by
    rw [← inter_iUnion, iUnion_leftChartPieces_eq_univ hV hOne, inter_univ]
  have hdisj' : Pairwise (Disjoint on fun j => f ⁻¹' (S ∩ C j)) :=
    fun _ _ hij => (hdisj hij).preimage f
  rw [map_left_mul_apply _ g hS, ← hcover, preimage_iUnion,
    measure_iUnion hdisj hpart, measure_iUnion hdisj' (fun j => (hpart j).preimage hpre)]
  apply tsum_congr
  intro j
  have hs' : S ∩ C j ⊆ leftChartSet (denseSeq G j) V :=
    inter_subset_right.trans (leftChartPieces_sub V j)
  have hsub : f ⁻¹' (S ∩ C j) ⊆ leftChartSet (g⁻¹ * denseSeq G j) V := by
    rw [← preimage_leftChartSet g (denseSeq G j) V]
    exact preimage_mono hs'
  rw [gluedLeftMeasure_apply m hV hOne hlocal (g⁻¹ * denseSeq G j) ((hpart j).preimage hpre) hsub,
    gluedLeftMeasure_apply m hV hOne hlocal (denseSeq G j) (hpart j) hs']
  congr 1
  ext x
  simp only [f, mem_preimage, mul_assoc, mul_inv_cancel_left]

end CompactIncidence
