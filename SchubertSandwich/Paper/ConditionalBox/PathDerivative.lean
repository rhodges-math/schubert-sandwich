import SchubertSandwich.Paper.ConditionalTargetIntervals
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Derivative estimates for the free coordinate in a slab -/

namespace Sandwich


/-- Contracting the chart derivative against the normal controls the one
unconstrained coordinate by the other tangent coordinates and the chart speed. -/
theorem targetSlab_row_bound {d : ℕ} {ι : Type*} [Fintype ι]
    (box : TargetSlab d) (hbox : box.Valid) (normal ydot udot : Fin d → ℝ)
    (vdot : ι → ℝ) (jacobian : Fin d → ι → ℝ) (rowBound : ℝ)
    (hnormal : ∀ i, box.lower i ≤ |normal i| ∧ |normal i| ≤ box.upper i)
    (hrow : ∀ k, |∑ i, normal i * jacobian i k| ≤ rowBound)
    (hy : ∀ i, ydot i = ∑ k, jacobian i k * vdot k)
    (hp : ∀ i ≠ box.pivot, ydot i = box.halfWidth i * udot i) :
    |ydot box.pivot| ≤
      (rowBound * (∑ k, |vdot k|) +
        ∑ i ∈ Finset.univ.erase box.pivot, box.upper i * box.halfWidth i * |udot i|) /
        box.lower box.pivot := by
  let j := box.pivot
  have hcomm : (∑ i, normal i * ydot i) = ∑ k, (∑ i, normal i * jacobian i k) * vdot k := by
    simp_rw [hy, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have htotal : |∑ i, normal i * ydot i| ≤ rowBound * (∑ k, |vdot k|) := by
    rw [hcomm, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hrow k) (abs_nonneg _)
  have hrest :
      |∑ i ∈ Finset.univ.erase j, normal i * ydot i| ≤
        ∑ i ∈ Finset.univ.erase j, box.upper i * box.halfWidth i * |udot i| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    have hd := (hbox.1 i).1
    rw [hp i (Finset.mem_erase.mp hi).1, abs_mul, abs_mul, abs_of_nonneg hd, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hnormal i).2 hd) (abs_nonneg _)
  have hj : normal j * ydot j = (∑ i, normal i * ydot i) -
      ∑ i ∈ Finset.univ.erase j, normal i * ydot i := by
    have he := Finset.sum_erase_add Finset.univ (fun i => normal i * ydot i)
      (Finset.mem_univ j)
    linarith
  apply (le_div_iff₀ hbox.2).mpr
  calc
    |ydot j| * box.lower j ≤ |ydot j| * |normal j| :=
      mul_le_mul_of_nonneg_left (hnormal j).1 (abs_nonneg _)
    _ = |normal j * ydot j| := by rw [abs_mul, mul_comm]
    _ ≤ |∑ i, normal i * ydot i| + |∑ i ∈ Finset.univ.erase j, normal i * ydot i| := by
      rw [hj]
      exact abs_sub _ _
    _ ≤ _ := add_le_add htotal hrest
open Set Filter
open scoped Topology

private theorem chartOutput_deriv {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {f : (ι → ℝ) → Fin d → ℝ} {v : ℝ → ι → ℝ} {s : ℝ}
    (hf : DifferentiableAt ℝ f (v s)) (hv : DifferentiableAt ℝ v s) (i : Fin d) :
    HasDerivAt (fun t => f (v t) i)
      (∑ j, (fderiv ℝ f (v s) (Pi.single j 1)) i * deriv (fun t => v t j) s) s := by
  let p : (Fin d → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let A := fderiv ℝ f (v s)
  let D := deriv v s
  have h := (p.hasFDerivAt.comp (v s) hf.hasFDerivAt).comp_hasDerivAt s hv.hasDerivAt
  have hd (j : ι) : D j = deriv (fun t => v t j) s := by
    have hp : HasDerivAt (fun t => v t j) (D j) s :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).hasFDerivAt.comp_hasDerivAt s
        hv.hasDerivAt
    exact hp.deriv.symm
  have he : (A D) i = ∑ j, (A (Pi.single j 1)) i * deriv (fun t => v t j) s := by
    have hD : (∑ j : ι, Pi.single j (D j)) = D := by
      ext k
      simp only [Finset.sum_apply, Finset.sum_pi_single, Finset.mem_univ, ite_true]
    conv_lhs => rw [← hD]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hs : Pi.single j (D j) = (D j) • Pi.single j (1 : ℝ) := by
      ext k
      by_cases hk : k = j
      · subst k
        simp
      · simp [Pi.single_eq_of_ne hk]
    rw [hs, map_smul, Pi.smul_apply, smul_eq_mul, hd, mul_comm]
  rw [← he]
  exact h

/-- Along each smooth piece, differentiate all constrained output coordinates to obtain the
normal-weighted bound for the speed in the free output coordinate. -/
theorem targetSlab_path_speed {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (box : TargetSlab d) (hbox : box.Valid) {f : (ι → ℝ) → Fin d → ℝ}
    {v : ℝ → ι → ℝ} {u : ℝ → Fin d → ℝ} {s rowBound : ℝ} (normal : Fin d → ℝ)
    (hf : DifferentiableAt ℝ f (v s)) (hv : DifferentiableAt ℝ v s)
    (hu : DifferentiableAt ℝ u s)
    (hrow : ∀ k : ι, |∑ i, normal i * (fderiv ℝ f (v s) (Pi.single k 1)) i| ≤ rowBound)
    (hb : ∀ i, box.lower i ≤ |normal i| ∧ |normal i| ≤ box.upper i)
    (hoff : ∀ i ≠ box.pivot, (fun t => f (v t) i) =ᶠ[𝓝 s]
      (fun t => box.center i + box.halfWidth i * u t i)) :
    |deriv (fun t => f (v t) box.pivot) s| ≤
      (rowBound * (∑ k, |deriv (fun t => v t k) s|) +
        ∑ i ∈ Finset.univ.erase box.pivot,
          box.upper i * box.halfWidth i * |deriv (fun t => u t i) s|) /
        box.lower box.pivot := by
  apply targetSlab_row_bound box hbox normal
    (fun i => deriv (fun t => f (v t) i) s)
    (fun i => deriv (fun t => u t i) s)
    (fun j => deriv (fun t => v t j) s)
    (fun i j => (fderiv ℝ f (v s) (Pi.single j 1)) i) rowBound hb hrow
    (fun i => (chartOutput_deriv hf hv i).deriv)
  intro i hi
  have hu' : DifferentiableAt ℝ (fun t => u t i) s :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).differentiableAt.comp s hu)
  rw [(hoff i hi).deriv_eq]
  exact ((hu'.hasDerivAt.const_mul _).const_add _).deriv

end Sandwich
