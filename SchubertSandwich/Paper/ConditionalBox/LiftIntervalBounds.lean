import SchubertSandwich.Paper.ConditionalBox.IntervalUnionBounds
import SchubertSandwich.Paper.ConditionalBox.RankLengthBound

/-! # Component bounds after projecting a compact algebraic lift -/

noncomputable section

namespace Sandwich

open RealAlgebraicSets Set
open scoped ENNReal

/-- In rank at least two the variables and degrees of the box polynomial fit a common rank power. -/
theorem targetSlab_rank_bounds {n dim degree : ℕ} (hn : 2 ≤ n)
    (hdim : dim ≤ 8 * (2 * (n * n))) (hdegree : degree ≤ 16 * (2 * (n * n)) + 4) :
    2 * (n * n) ≤ n ^ 8 ∧ dim ≤ n ^ 8 ∧ degree ≤ n ^ 8 := by
  have hN : 64 ≤ n ^ 6 := (by decide : 64 ≤ 2 ^ 6).trans (Nat.pow_le_pow_left hn 6)
  have hb : 64 * n ^ 2 ≤ n ^ 8 := by
    calc
      _ ≤ n ^ 6 * n ^ 2 := Nat.mul_le_mul_right _ hN
      _ = _ := by rw [← pow_add]
  have hD : 16 * (2 * (n * n)) + 4 ≤ 64 * n ^ 2 := by
    rw [pow_two]
    nlinarith
  refine ⟨(by omega : 2 * (n * n) ≤ 16 * (2 * (n * n)) + 4).trans (hD.trans hb), ?_, ?_⟩
  · exact hdim.trans ((by omega : 8 * (2 * (n * n)) ≤ 16 * (2 * (n * n)) + 4).trans (hD.trans hb))
  · exact hdegree.trans (hD.trans hb)

/-- From the compact algebraic representation, each component of the projected union is
a compact interval of width at most the uniform power-of-two bound. -/
theorem targetSlab_components_of_lift {n dim degree constant : ℕ} (hn : 2 ≤ n)
    (c : TargetChart n) [Fintype c.Free] [DecidableEq c.Free]
    {box : TargetSlab (2 * (n * n))} (hbox : box.Valid)
    {f : (c.Free → ℝ) → Fin (2 * (n * n)) → ℝ}
    (hf : ∀ x ∈ c.domain, DifferentiableAt ℝ f x) {τ : ℝ} (hτ : 0 ≤ τ)
    (p : MvPolynomial (Fin dim) ℝ) (hdegree : p.totalDegree ≤ degree)
    (hDim : dim ≤ 8 * (2 * (n * n))) (hDegree : degree ≤ 16 * (2 * (n * n)) + 4)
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
          s t (roadmapPathBound k degree constant)))
    (hJ : ((fun z : EuclideanSpace ℝ (Fin dim) => targetSlabOutput box f τ (z.ofLp ∘ coord)) ''
      algebraicZeroSet p) = box.admissibleProjection c f τ) :
    let J := box.admissibleProjection c f τ
    Finite (ConnectedComponents J) ∧ ∀ y ∈ J, ∃ a b : ℝ, a ≤ b ∧
      connectedComponentIn J y = Icc a b ∧
      b - a ≤ box.widthBound ((2 ^ (n ^ (max (2 * 8 + 3) (2 * 8 * constant) + 1)) : ℕ) : ℝ) τ := by
  intro J
  obtain ⟨hc, m, a, b, hm, hab, hUnion, hw⟩ :=
    targetSlab_interval_images c hbox hf hτ p hdegree hBox coord hLocal hPath
  let M : ℕ := (2 * max degree 1) ^ dim
  have he := congrArg (fun A : Set ℝ => ENat.card (ConnectedComponents A) ≤ (M : ℕ∞)) hJ
  have hc' : ENat.card (ConnectedComponents J) ≤ (M : ℕ∞) := he.mp hc
  refine ⟨ENat.card_lt_top.mp (hc'.trans_lt (ENat.natCast_lt_top _)), ?_⟩
  intro y hy
  let d := 2 * (n * n)
  let L := Real.sqrt (max 1 dim : ℕ) * (roadmapPathBound dim degree constant : ℝ)
  let F := (d : ℝ) * Real.sqrt d + 1
  let W := ∑ i ∈ Finset.univ.erase box.pivot, box.upper i * box.halfWidth i
  let B := L / box.lower box.pivot * (F * τ + W)
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ =>
    mul_nonneg ((hbox.1 i).2.1.trans (hbox.1 i).2.2.1) (hbox.1 i).1
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hB : 0 ≤ B := mul_nonneg (div_nonneg hL hbox.2.le)
    (add_nonneg (mul_nonneg hF hτ) hW)
  obtain ⟨l, r, hlr, he, hb⟩ :=
    intervalUnion_component_bound (hJ.symm.trans hUnion) hm hab hB hw hy
  obtain ⟨hd, hdim, hdegree'⟩ := targetSlab_rank_bounds hn hDim hDegree
  exact ⟨l, r, hlr, he, hb.trans (targetSlab_width_le_rank (constant := constant)
    hbox hn (by decide : 1 ≤ 8) hd hdim hdegree' hτ)⟩

end Sandwich
