import SchubertSandwich.RealAlgebraicSets.PathsInCoordinateBoxes
import SchubertSandwich.Paper.ConditionalTargetLiftProjection
import SchubertSandwich.Paper.ConditionalBox.PathDerivative
import SchubertSandwich.RealAlgebraicSets.PiecewiseVariation
import SchubertSandwich.RealAlgebraicSets.CoordinateVariation

/-! # The endpoint estimate for a smooth path in a chart slab -/

namespace Sandwich

open RealAlgebraicSets Set Filter
open scoped ENNReal Topology

/-- Integrate the derivative row bound on each smooth piece of a path in the lifted slab. -/
theorem targetSlab_path_displacement {ι : Type*} [Fintype ι] [DecidableEq ι] {d k : ℕ}
    {box : TargetSlab d} (hbox : box.Valid) {domain : Set (ι → ℝ)}
    {f : (ι → ℝ) → Fin d → ℝ} (hf : ∀ x ∈ domain, DifferentiableAt ℝ f x)
    {τ rowBound : ℝ} (hτ : 0 ≤ τ) (hrow : 0 ≤ rowBound)
    (original : TargetSlabOriginal ι d → Fin k)
    {s t : EuclideanSpace ℝ (Fin k)} {B : ℝ≥0∞} (hB : B ≠ ∞)
    {S : Set (EuclideanSpace ℝ (Fin k))}
    (hS : ∀ z ∈ S,
      let x := fun i => z (original (.inl i))
      let normal := fun i => z (original (.inr (.inl i)))
      let offset := fun i => z (original (.inr (.inr i)))
      x ∈ domain ∧ (∀ j : ι,
        |∑ i, normal i * (fderiv ℝ f x (Pi.single j 1)) i| ≤ rowBound) ∧
      (∀ i, box.lower i ≤ |normal i| ∧ |normal i| ≤ box.upper i) ∧
      ∀ i ≠ box.pivot, f x i = box.center i + box.halfWidth i * offset i)
    (γ : BoundedSmoothBoxPath S s t B) :
    |targetSlabOutput box f τ (t.ofLp ∘ original) -
      targetSlabOutput box f τ (s.ofLp ∘ original)| ≤
      B.toReal / box.lower box.pivot *
        ((Fintype.card ι * rowBound + τ) +
          ∑ i ∈ Finset.univ.erase box.pivot, box.upper i * box.halfWidth i) := by
  let E := EuclideanSpace ℝ (Fin k)
  let V : E →L[ℝ] (ι → ℝ) :=
    ContinuousLinearMap.pi fun i => EuclideanSpace.proj (original (.inl i))
  let U : E →L[ℝ] (Fin d → ℝ) :=
    ContinuousLinearMap.pi fun i => EuclideanSpace.proj (original (.inr (.inr i)))
  let v (r : ℝ) := V (γ.path r)
  let u (r : ℝ) := U (γ.path r)
  let N (r : ℝ) (i : Fin d) := γ.path r (original (.inr (.inl i)))
  let g (r : ℝ) := f (v r) box.pivot
  let coord : ι ⊕ Fin d → ℝ → ℝ := Sum.elim (fun i r => v r i) (fun i r => u r i)
  let j := box.pivot
  let A := box.lower j
  have hA : 0 < A := hbox.2
  have hA₁ : A ≤ 1 := (hbox.1 j).2.2.1.trans (hbox.1 j).2.2.2
  let w : ι ⊕ Fin d → ℝ := Sum.elim (fun _ => rowBound / A)
    (fun i => if i = j then 0 else box.upper i * box.halfWidth i / A)
  have hw (i : ι ⊕ Fin d) : 0 ≤ w i := by
    cases i with
    | inl i => exact div_nonneg hrow hA.le
    | inr i =>
      dsimp only [w, Sum.elim_inr]
      split
      · rfl
      · exact div_nonneg (mul_nonneg ((hbox.1 i).2.1.trans (hbox.1 i).2.2.1)
          (hbox.1 i).1) hA.le
  have hdata (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      v r ∈ domain ∧
      (∀ j : ι, |∑ i, N r i * (fderiv ℝ f (v r) (Pi.single j 1)) i| ≤ rowBound) ∧
      (∀ i, box.lower i ≤ |N r i| ∧ |N r i| ≤ box.upper i) ∧
      ∀ i ≠ j, f (v r) i = box.center i + box.halfWidth i * u r i :=
    hS _ (γ.mapsTo hr)
  let coordIndex : (ι ⊕ Fin d) → Fin k := Sum.elim
    (fun i => original (.inl i)) (fun i => original (.inr (.inr i)))
  have hcoord (i : ι ⊕ Fin d) : coord i = fun r => γ.path r (coordIndex i) := by
    cases i <;> rfl
  have hvar (i : ι ⊕ Fin d) : eVariationOn (coord i) (Icc 0 1) ≤ B := by
    rw [hcoord]
    exact (eVariationOn_euclidean_coord_le γ.path _ (coordIndex i)).trans γ.length_le
  have hbv (i : ι ⊕ Fin d) : BoundedVariationOn (coord i) (Icc 0 1) :=
    ne_top_of_le_ne_top hB (hvar i)
  have hcv (i : ι ⊕ Fin d) : ContinuousOn (coord i) (Icc 0 1) := by
    rw [hcoord]
    exact (EuclideanSpace.proj (coordIndex i)).continuous.comp_continuousOn γ.continuousOn
  have hcg : ContinuousOn g (Icc 0 1) := by
    have hc : ContinuousOn f domain := fun x hx => (hf x hx).continuousAt.continuousWithinAt
    exact (continuous_apply j).comp_continuousOn (hc.comp
      (V.continuous.comp_continuousOn γ.continuousOn) (fun r hr => (hdata r hr).1))
  have hpiece (k : Fin γ.pieces) :
      Ioo (γ.knots k.castSucc) (γ.knots k.succ) ⊆ Icc (0 : ℝ) 1 := by
    have h0 := γ.knots_strictMono.monotone (Fin.zero_le k.castSucc)
    have h1 := γ.knots_strictMono.monotone (Fin.le_last k.succ)
    rw [γ.firstKnot] at h0
    rw [γ.lastKnot] at h1
    exact fun _ hr => ⟨h0.trans hr.1.le, hr.2.le.trans h1⟩
  have hdiff (k : Fin γ.pieces) (r : ℝ) (hr : r ∈ Ioo (γ.knots k.castSucc) (γ.knots k.succ)) :
      DifferentiableAt ℝ γ.path r :=
    ((γ.smooth_on_piece k).differentiableOn (by norm_num) r hr).differentiableAt
      (isOpen_Ioo.mem_nhds hr)
  have hdf (k : Fin γ.pieces) (i : ι ⊕ Fin d) :
      DifferentiableOn ℝ (coord i) (Ioo (γ.knots k.castSucc) (γ.knots k.succ)) := by
    intro r hr
    rw [hcoord]
    exact ((EuclideanSpace.proj (coordIndex i)).differentiableAt.comp r
      (hdiff k r hr)).differentiableWithinAt
  have hdg (k : Fin γ.pieces) :
      DifferentiableOn ℝ g (Ioo (γ.knots k.castSucc) (γ.knots k.succ)) := by
    intro r hr
    have h :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) j).differentiableAt.comp r
      ((hf _ (hdata r (hpiece k hr)).1).comp r (V.differentiableAt.comp r (hdiff k r hr)))
    exact h.differentiableWithinAt
  have hbound (k : Fin γ.pieces) (r : ℝ) (hr : r ∈ Ioo (γ.knots k.castSucc) (γ.knots k.succ)) :
      |deriv g r| ≤ ∑ i, w i * |deriv (coord i) r| := by
    obtain ⟨hD, hN, hNB, _⟩ := hdata r (hpiece k hr)
    have hoff (i : Fin d) (hi : i ≠ j) : (fun t => f (v t) i) =ᶠ[𝓝 r]
        (fun t => box.center i + box.halfWidth i * u t i) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun t ht =>
        (hdata t (hpiece k ht)).2.2.2 i hi
    refine (targetSlab_path_speed box hbox (N r) (hf _ hD)
      (V.differentiableAt.comp r (hdiff k r hr)) (U.differentiableAt.comp r (hdiff k r hr))
      hN hNB hoff).trans_eq ?_
    rw [Fintype.sum_sum_type]
    simp only [coord, w, Sum.elim_inl, Sum.elim_inr, ← Finset.mul_sum, add_div]
    congr 1
    · ring
    · rw [Finset.sum_div]
      have hz : (if j = j then (0 : ℝ) else box.upper j * box.halfWidth j / A) *
          |deriv (fun t => u t j) r| = 0 := by simp
      rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j), hz, add_zero]
      apply Finset.sum_congr rfl
      intro i hi
      rw [ite_eq_right (Finset.mem_erase.mp hi).1]
      change box.upper i * box.halfWidth i * |deriv (fun t => u t i) r| / A = _
      ring
  have hI : Icc (γ.knots 0) (γ.knots (Fin.last γ.pieces)) = Icc (0 : ℝ) 1 := by
    rw [γ.firstKnot, γ.lastKnot]
  have hlen := abs_sub_le_piecewise_variation coord g w γ.knots
    γ.knots_strictMono hw (fun i => hI.symm ▸ hcv i) (hI.symm ▸ hcg)
    (fun i => hI.symm ▸ hbv i) hdf hdg hbound
  rw [γ.firstKnot, γ.lastKnot] at hlen
  have hsum : (∑ i, w i) =
      ((Fintype.card ι * rowBound) +
        ∑ i ∈ Finset.univ.erase j, box.upper i * box.halfWidth i) / A := by
    rw [Fintype.sum_sum_type]
    simp only [w, Sum.elim_inl, Sum.elim_inr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [add_div, Finset.sum_div]
    congr 1
    · ring
    · rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j)]
      rw [ite_eq_left rfl, add_zero]
      exact Finset.sum_congr rfl fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1
  have hd : |g 1 - g 0| ≤ B.toReal * (∑ i, w i) := by
    refine hlen.trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hB (hvar i)) (hw i)).trans_eq (mul_comm _ _)
  have hu : |u 1 j - u 0 j| ≤ B.toReal := by
    have h := (hbv (.inr j)).dist_le (x := 1) (y := 0) (by simp) (by simp)
    rw [Real.dist_eq] at h
    exact h.trans (ENNReal.toReal_mono hB (hvar (.inr j)))
  let W := ∑ i ∈ Finset.univ.erase j, box.upper i * box.halfWidth i
  rw [hsum] at hd
  have hτA : τ ≤ τ / A := (le_div_iff₀ hA).mpr (mul_le_of_le_one_right hτ hA₁)
  change |f (V t) j + τ * U t j - (f (V s) j + τ * U s j)| ≤ _
  have hout₀ : f (V s) j + τ * U s j = g 0 + τ * u 0 j :=
    (congrArg (fun x => f (V x) j + τ * U x j) γ.atZero).symm
  have hout₁ : f (V t) j + τ * U t j = g 1 + τ * u 1 j :=
    (congrArg (fun x => f (V x) j + τ * U x j) γ.atOne).symm
  rw [hout₀, hout₁]
  calc
    _ = |(g 1 - g 0) + τ * (u 1 j - u 0 j)| := congrArg abs (by ring)
    _ ≤ |g 1 - g 0| + |τ * (u 1 j - u 0 j)| := abs_add_le _ _
    _ = |g 1 - g 0| + τ * |u 1 j - u 0 j| := by rw [abs_mul, abs_of_nonneg hτ]
    _ ≤ B.toReal * ((Fintype.card ι * rowBound + W) / A) + τ * B.toReal :=
      add_le_add hd (mul_le_mul_of_nonneg_left hu hτ)
    _ ≤ B.toReal * ((Fintype.card ι * rowBound + W) / A) + (τ / A) * B.toReal :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right hτA ENNReal.toReal_nonneg)
    _ = _ := by change _ = B.toReal / A * ((Fintype.card ι * rowBound + τ) + W); ring

end Sandwich
