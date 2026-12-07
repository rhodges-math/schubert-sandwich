import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.ContinuousInverse
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Ring.Units

/-! # A local vector field lifting a regular coordinate direction

In the active-coordinate neighborhood of a regular value, the linear
constraints on the tangent field are solved using a fixed right inverse
at the base point and smoothly inverting a nearby endomorphism.
-/

namespace RealAlgebraicSets

open Filter Set ContinuousLinearMap

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The derivative equation at a regular point admits a local smooth choice
of solution for each prescribed target vector. -/
theorem exists_local_derivative_lift {H : E → F} (hH : ContDiff ℝ 2 H) (x : E)
    (hreg : Function.Surjective (fderiv ℝ H x)) (e : F) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∃ v : E → E, ContDiffOn ℝ 1 v U ∧
      ∀ y ∈ U, fderiv ℝ H y (v y) = e := by
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨s, hs⟩ := ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional hreg
  let B (y : E) : F →L[ℝ] F := (fderiv ℝ H y).comp s
  have hB : ContDiff ℝ 1 B := (hH.fderiv_right (by norm_num)).clm_comp contDiff_const
  have hBx : B x = 1 := by ext u; exact hs u
  let U : Set E := B ⁻¹' {A : F →L[ℝ] F | IsUnit A}
  have hU : IsOpen U := Units.isOpen.preimage hB.continuous
  have hx : x ∈ U := by
    change IsUnit (B x)
    simp [hBx]
  let v (y : E) : E := s (Ring.inverse (B y) e)
  refine ⟨U, hU, hx, v, ?_, ?_⟩
  · intro y hy
    obtain ⟨u, hu⟩ := (show IsUnit (B y) from hy)
    have hinv : ContDiffAt ℝ 1 Ring.inverse (B y) := by
      rw [← hu]
      exact contDiffAt_ringInverse ℝ u
    have hsol : ContDiffAt ℝ 1 (fun z => Ring.inverse (B z) e) y :=
      (hinv.comp y hB.contDiffAt).clm_apply contDiffAt_const
    exact (s.contDiff.contDiffAt.comp y hsol).contDiffWithinAt
  · intro y hy
    have hu := Ring.mul_inverse_cancel (B y) (show IsUnit (B y) from hy)
    exact congrArg (fun A : F →L[ℝ] F => A e) hu

/-- Restricting a submersion to the image of a right inverse gives a local continuous section. -/
theorem exists_local_section_of_surj_deriv {H : E → F} (hH : ContDiff ℝ 1 H) (x : E)
    (hsurj : Function.Surjective (fderiv ℝ H x)) :
    ∃ V : Set F, IsOpen V ∧ H x ∈ V ∧ ∃ r : F → E, ContinuousOn r V ∧
      r (H x) = x ∧ ∀ v ∈ V, H (r v) = v := by
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  obtain ⟨s, hs⟩ := ContinuousLinearMap.HasRightInverse.of_surjective_of_finiteDimensional hsurj
  let slice (u : F) := x + s u
  let G := H ∘ slice
  have hs0 : slice 0 = x := by simp [slice]
  have hsD : HasFDerivAt slice s (0 : F) := s.hasFDerivAt.const_add x
  have hHs : HasFDerivAt H (fderiv ℝ H x) (slice 0) := by
    rw [hs0]
    exact (hH.differentiable one_ne_zero x).hasFDerivAt
  have hcomp : (fderiv ℝ H x).comp s = ContinuousLinearMap.id ℝ F :=
    ContinuousLinearMap.ext hs
  have hD : HasFDerivAt G (ContinuousLinearEquiv.refl ℝ F).toContinuousLinearMap (0 : F) := by
    have hd := hHs.comp 0 hsD
    rw [hcomp] at hd
    exact hd
  have hG : ContDiff ℝ 1 G := hH.comp (contDiff_const.add s.contDiff)
  let e := hG.contDiffAt.toOpenPartialHomeomorph G hD (by norm_num)
  have hsource : 0 ∈ e.source :=
    hG.contDiffAt.mem_toOpenPartialHomeomorph_source hD (by norm_num)
  have he : (e : F → F) = G :=
    hG.contDiffAt.toOpenPartialHomeomorph_coe hD (by norm_num)
  have hbase : e 0 = H x := by rw [he]; exact congrArg H hs0
  have htarget : H x ∈ e.target := hbase ▸ e.map_source hsource
  refine ⟨e.target, e.open_target, htarget, slice ∘ e.symm, ?_, ?_, ?_⟩
  · exact (continuous_const.add s.continuous).comp_continuousOn e.continuousOn_symm
  · change slice (e.symm (H x)) = x
    rw [← hbase, e.left_inv hsource, hs0]
  · intro y hy
    change G (e.symm y) = y
    rw [← he]
    exact e.right_inv hy

omit [NormedSpace ℝ E] in
/-- All constraints that are inactive at a point stay strictly positive
in a sufficiently small common neighborhood. -/
theorem exists_open_inactive_constraints {ι : Type*} [Finite ι] (q : ι → E → ℝ)
    (hq : ∀ i, Continuous (q i)) (x : E) :
    ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ∀ i, 0 < q i x → 0 < q i y := by
  classical
  let := Fintype.ofFinite ι
  let s : Finset ι := Finset.univ.filter (fun i => 0 < q i x)
  let U : Set E := ⋂ i ∈ s, (q i) ⁻¹' Ioi 0
  have hU : IsOpen U := isOpen_biInter_finset fun i _ => isOpen_Ioi.preimage (hq i)
  refine ⟨U, hU, ?_, ?_⟩
  · simp [U, s]
  · intro y hy i hi
    have himem : i ∈ s := by simp [s, hi]
    exact mem_iInter.mp (mem_iInter.mp hy i) himem

end RealAlgebraicSets
