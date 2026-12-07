import SchubertSandwich.RealAlgebraicSets.ComponentImages
import SchubertSandwich.Paper.ConditionalBox.SlabIntervals
import SchubertSandwich.RealAlgebraicSets.MilnorEuclidean
import SchubertSandwich.Paper.ConditionalBox.PathEstimates
import SchubertSandwich.RealAlgebraicSets.RoadmapProof.RecursionSlice

/-! # The endpoint estimate in the image of the bounded algebraic lift -/

noncomputable section

namespace Sandwich

open RealAlgebraicSets Set
open scoped ENNReal

private theorem compact_unit_zeroSet {dim : ℕ} (p : MvPolynomial (Fin dim) ℝ)
    (hBox : ∀ x ∈ algebraicZeroSet p, ∀ i, |x.ofLp i| ≤ 1) :
    IsCompact (algebraicZeroSet p) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin dim => ℝ)
  let C : Set (Fin dim → ℝ) := Icc (-1) 1
  have hc : IsCompact (e.symm '' C) := isCompact_Icc.image e.symm.continuous
  apply hc.of_isClosed_subset (RoadmapProof.isClosed_algebraicZeroSet p)
  intro x hx
  refine ⟨e x, ?_, e.symm_apply_apply x⟩
  exact ⟨fun i => (abs_le.mp (hBox x hx i)).1, fun i => (abs_le.mp (hBox x hx i)).2⟩

/-- The projected intervals of a compact lifted slab satisfy the integrated weighted
endpoint bound, with the scaling factor of the coordinate box. -/
theorem targetSlab_interval_images {n dim degree constant : ℕ} (c : TargetChart n)
    [Fintype c.Free] [DecidableEq c.Free] {box : TargetSlab (2 * (n * n))}
    (hbox : box.Valid) {f : (c.Free → ℝ) → Fin (2 * (n * n)) → ℝ}
    (hf : ∀ x ∈ c.domain, DifferentiableAt ℝ f x) {τ : ℝ} (hτ : 0 ≤ τ)
    (p : MvPolynomial (Fin dim) ℝ) (hdegree : p.totalDegree ≤ degree)
    (hBox : ∀ x ∈ algebraicZeroSet p, ∀ i, |x.ofLp i| ≤ 1)
    (coord : TargetSlabOriginal c.Free (2 * (n * n)) → Fin dim)
    (hLocal : ∀ z ∈ algebraicZeroSet p,
      let x := fun i => z (coord (.inl i))
      let η := fun i => z (coord (.inr (.inl i)))
      let u := fun i => z (coord (.inr (.inr i)))
      x ∈ c.domain ∧ c.AdmissibleNormal f x τ η ∧
      (∀ i, box.lower i ≤ |η i| ∧ |η i| ≤ box.upper i) ∧
      ∀ i ≠ box.pivot, f x i = box.center i + box.halfWidth i * u i)
    (hPath : ∀ (k degree : ℕ) (p : MvPolynomial (Fin k) ℝ),
      p.totalDegree ≤ degree → ∀ (s t : EuclideanSpace ℝ (Fin k)),
        s ∈ algebraicZeroSet p → t ∈ connectedComponentIn (algebraicZeroSet p) s →
        connectedComponentIn (algebraicZeroSet p) s ⊆ Metric.closedBall 0 1 →
        Nonempty (BoundedSmoothPath (connectedComponentIn (algebraicZeroSet p) s)
          s t (roadmapPathBound k degree constant))) :
    let Z := algebraicZeroSet p
    let g (z : EuclideanSpace ℝ (Fin dim)) := targetSlabOutput box f τ (z.ofLp ∘ coord)
    let d := 2 * (n * n)
    let L := Real.sqrt (max 1 dim : ℕ) * (roadmapPathBound dim degree constant : ℝ)
    let W := L / box.lower box.pivot *
      (((d : ℝ) * Real.sqrt (d : ℝ) + 1) * τ +
        ∑ i ∈ Finset.univ.erase box.pivot, box.upper i * box.halfWidth i)
    (ENat.card (ConnectedComponents (g '' Z)) ≤ ((2 * max degree 1) ^ dim : ℕ)) ∧
      ∃ (m : ℕ) (a b : Fin m → ℝ), m ≤ (2 * max degree 1) ^ dim ∧
        (∀ i, a i ≤ b i) ∧ g '' Z = ⋃ i, Icc (a i) (b i) ∧
        ∀ i, b i - a i ≤ W := by
  intro Z g d L W
  let V (z : EuclideanSpace ℝ (Fin dim)) (j : c.Free) := z (coord (.inl j))
  let U (z : EuclideanSpace ℝ (Fin dim)) := z (coord (.inr (.inr box.pivot)))
  have hv : Continuous V := continuous_pi fun i =>
    (EuclideanSpace.proj (coord (.inl i))).continuous
  have hu : Continuous U := (EuclideanSpace.proj (coord (.inr (.inr box.pivot)))).continuous
  have hV : MapsTo V Z c.domain := fun z hz => (hLocal z hz).1
  have hfc : ContinuousOn f c.domain := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have hg : ContinuousOn g Z :=
    ((continuous_apply box.pivot).comp_continuousOn (hfc.comp hv.continuousOn hV)).add
      (continuousOn_const.mul hu.continuousOn)
  have hcount := algebraicZeroSet_components_le p hdegree
  refine ⟨(componentCount_image_le hg).trans hcount,
    component_images_as_intervals (compact_unit_zeroSet p hBox) hg hcount ?_⟩
  intro s hs t ht
  obtain ⟨γ⟩ := roadmap_box_path hPath p hdegree hBox hs ht
  have hfin : ENNReal.ofReal (Real.sqrt (max 1 dim : ℕ)) *
      (roadmapPathBound dim degree constant : ℝ≥0∞) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.natCast_ne_top _)
  have h := targetSlab_endpoint_estimate c hbox hf hτ coord hfin
    (fun z hz => hLocal z (connectedComponentIn_subset Z s hz)) γ
  have hlength : (eVariationOn γ.path (Icc 0 1)).toReal ≤ L := by
    have hv := ENNReal.toReal_mono hfin γ.length_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _),
      ENNReal.toReal_natCast] at hv
    exact hv
  have hWeight : 0 ≤ ((d : ℝ) * Real.sqrt (d : ℝ) + 1) * τ +
      ∑ i ∈ Finset.univ.erase box.pivot, box.upper i * box.halfWidth i := by
    refine add_nonneg (mul_nonneg (by positivity) hτ) (Finset.sum_nonneg fun i _ => ?_)
    exact mul_nonneg ((hbox.1 i).2.1.trans (hbox.1 i).2.2.1) (hbox.1 i).1
  change |g t - g s| ≤ _ at h
  exact (le_abs_self _).trans (h.trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hlength hbox.2.le) hWeight))

end Sandwich
