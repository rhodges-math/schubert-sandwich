import SchubertSandwich.Paper.ConditionalBox.ChartNormals
import SchubertSandwich.Paper.ConditionalBox.PathDisplacement

/-! # The differential and endpoint estimates -/

namespace Sandwich

open RealAlgebraicSets Set Filter
open scoped ENNReal Topology

local notation "d[" n "]" => (2 * (n * n))

/-- The differential inequality (6.19) holds on each smooth piece, with
the sum over all coordinates of the signed box. -/
theorem targetSlab_path_differential {n : ℕ} (c : TargetChart n)
    [Fintype c.Free] [DecidableEq c.Free] {box : TargetSlab d[n]} (hbox : box.Valid)
    {f : (c.Free → ℝ) → Fin d[n] → ℝ} {x : ℝ → c.Free → ℝ} {u : ℝ → Fin d[n] → ℝ}
    {s τ : ℝ} (hτ : 0 ≤ τ) {η : Fin d[n] → ℝ}
    (hf : DifferentiableAt ℝ f (x s)) (hx : DifferentiableAt ℝ x s)
    (hu : DifferentiableAt ℝ u s) (hη : c.AdmissibleNormal f (x s) τ η)
    (hbin : ∀ i, box.lower i ≤ |η i| ∧ |η i| ≤ box.upper i)
    (hoff : ∀ i ≠ box.pivot, (fun t => f (x t) i) =ᶠ[𝓝 s]
      (fun t => box.center i + box.halfWidth i * u t i)) :
    |deriv (fun t => f (x t) box.pivot) s| ≤
      ((d[n] : ℕ) * τ * (∑ j, |deriv (fun t => c.coordinate (x t) j) s|) +
        ∑ i ∈ Finset.univ.erase box.pivot,
          box.upper i * box.halfWidth i * |deriv (fun t => u t i) s|) / box.lower box.pivot := by
  let e : c.Free ↪ Fin d[n] := ⟨Subtype.val, Subtype.val_injective⟩
  have hcoord (j : c.Free) : (fun t => c.coordinate (x t) j.val) = fun t => x t j := by
    funext t
    rw [TargetChart.coordinate, dite_eq_left j.property]
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun j : Fin d[n] => |deriv (fun t => c.coordinate (x t) j) s|)
    (Finset.subset_univ (Finset.univ.map e)) (fun _ _ _ => abs_nonneg _)
  rw [Finset.sum_map] at hsum
  simp only [e, Function.Embedding.coeFn_mk, hcoord] at hsum
  refine (targetSlab_path_speed box hbox η hf hx hu (hη.chartNormal c hτ).2.2 hbin hoff).trans ?_
  apply div_le_div_of_nonneg_right _ hbox.2.le
  exact add_le_add (mul_le_mul_of_nonneg_left hsum (mul_nonneg (by positivity) hτ)) le_rfl

/-- The endpoint estimate (6.20) uses the length of the given path, with
the coefficient `d * √d + 1` for the perturbation tolerance. -/
theorem targetSlab_endpoint_estimate {n k : ℕ} (c : TargetChart n)
    [Fintype c.Free] [DecidableEq c.Free] {box : TargetSlab d[n]} (hbox : box.Valid)
    {f : (c.Free → ℝ) → Fin d[n] → ℝ} (hf : ∀ x ∈ c.domain, DifferentiableAt ℝ f x)
    {τ : ℝ} (hτ : 0 ≤ τ) (coord : TargetSlabOriginal c.Free d[n] → Fin k)
    {s t : EuclideanSpace ℝ (Fin k)} {B : ℝ≥0∞} (hB : B ≠ ∞)
    {S : Set (EuclideanSpace ℝ (Fin k))}
    (hLocal : ∀ z ∈ S,
      let x := fun i => z (coord (.inl i))
      let η := fun i => z (coord (.inr (.inl i)))
      let u := fun i => z (coord (.inr (.inr i)))
      x ∈ c.domain ∧ c.AdmissibleNormal f x τ η ∧
      (∀ i, box.lower i ≤ |η i| ∧ |η i| ≤ box.upper i) ∧
      ∀ i ≠ box.pivot, f x i = box.center i + box.halfWidth i * u i)
    (γ : BoundedSmoothBoxPath S s t B) :
    let d := d[n]
    let L := (eVariationOn γ.path (Icc 0 1)).toReal
    |targetSlabOutput box f τ (t.ofLp ∘ coord) -
      targetSlabOutput box f τ (s.ofLp ∘ coord)| ≤
      L / box.lower box.pivot * (((d : ℝ) * Real.sqrt d + 1) * τ +
        ∑ i ∈ Finset.univ.erase box.pivot, box.upper i * box.halfWidth i) := by
  intro d L
  let κ := Real.sqrt (d : ℝ) * τ
  have hκ : 0 ≤ κ := mul_nonneg (Real.sqrt_nonneg _) hτ
  have hfin : eVariationOn γ.path (Icc 0 1) ≠ ∞ := ne_top_of_le_ne_top hB γ.length_le
  let δ : BoundedSmoothBoxPath S s t (eVariationOn γ.path (Icc 0 1)) :=
    { γ with length_le := le_rfl }
  have h := targetSlab_path_displacement hbox hf hτ hκ coord hfin
    (fun z hz => by
      obtain ⟨hx, hn, hbin, hoff⟩ := hLocal z hz
      refine ⟨hx, ?_, hbin, hoff⟩
      intro j
      rcases hn with ⟨_, hrow⟩
      cases hc : c.face with
      | none =>
        rw [hc] at hrow
        exact hrow j
      | some face =>
        rw [hc] at hrow
        change |chartNormalEntry f _ _ j| ≤ κ
        rw [hrow j, abs_zero]
        exact hκ) δ
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (div_nonneg ENNReal.toReal_nonneg hbox.2.le))
  have hFree : Fintype.card c.Free ≤ d := by
    simpa only [Fintype.card_fin] using
      Fintype.card_le_of_injective (Subtype.val : c.Free → Fin d) Subtype.val_injective
  have hsize : (Fintype.card c.Free : ℝ) ≤ (d : ℝ) := by exact_mod_cast hFree
  have hrow := mul_le_mul_of_nonneg_right hsize hκ
  have hprod : (d : ℝ) * κ + τ = ((d : ℝ) * Real.sqrt d + 1) * τ := by
    unfold κ
    ring
  rw [← hprod]
  exact add_le_add (add_le_add hrow le_rfl) le_rfl

end Sandwich
