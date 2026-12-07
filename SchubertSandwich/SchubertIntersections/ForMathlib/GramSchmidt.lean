import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.LinearAlgebra.Basis.Flag
import Lean.Elab.Tactic.Omega

/-!
# Continuity of Gram–Schmidt on independent families

Each Gram–Schmidt vector is continuous on linearly independent families.
Normalization remains continuous because these vectors are nonzero there.

## Main results

* `continuousOn_gramSchmidt` gives continuity of orthogonalization.
* `continuousOn_gramSchmidtNormed` gives continuity of normalization.
-/

namespace InnerProductSpace

universe u v w

variable {𝕜 : Type u} [RCLike 𝕜] {E : Type v}
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  {ι : Type w} [LinearOrder ι] [LocallyFiniteOrderBot ι] [WellFoundedLT ι]

/-- Every Gram–Schmidt vector varies continuously on the linearly independent families. -/
theorem continuousOn_gramSchmidt (i : ι) :
    ContinuousOn (fun f : ι → E => gramSchmidt 𝕜 f i) {f | LinearIndependent 𝕜 f} := by
  refine WellFounded.induction
    (C := fun k : ι => ContinuousOn (fun f : ι → E => gramSchmidt 𝕜 f k)
      {f | LinearIndependent 𝕜 f})
    (show WellFounded ((· < ·) : ι → ι → Prop) from wellFounded_lt) i ?_
  intro i ih
  have hformula : (fun f : ι → E => gramSchmidt 𝕜 f i) = fun f =>
        f i - ∑ j ∈ Finset.Iio i,
          (inner 𝕜 (gramSchmidt 𝕜 f j) (f i) / (‖gramSchmidt 𝕜 f j‖ : 𝕜) ^ 2) •
            gramSchmidt 𝕜 f j := by
    funext f
    exact eq_sub_of_add_eq (gramSchmidt_def'' 𝕜 f i).symm
  rw [hformula]
  apply (continuous_apply i).continuousOn.sub
  apply continuousOn_finsetSum
  intro j hj
  have hgj := ih j (Finset.mem_Iio.mp hj)
  have hnorm : ContinuousOn (fun f : ι → E => (‖gramSchmidt 𝕜 f j‖ : 𝕜))
        {f | LinearIndependent 𝕜 f} :=
    RCLike.continuous_ofReal.comp_continuousOn hgj.norm
  apply ((hgj.inner (continuous_apply i).continuousOn).div (hnorm.pow 2) ?_).smul hgj
  intro f hf
  apply pow_ne_zero
  simpa only [ne_eq, RCLike.ofReal_eq_zero, norm_eq_zero] using gramSchmidt_ne_zero j hf

/-- Normalized Gram–Schmidt vectors vary continuously on linearly independent families. -/
theorem continuousOn_gramSchmidtNormed (i : ι) :
    ContinuousOn (fun f : ι → E => gramSchmidtNormed 𝕜 f i)
      {f | LinearIndependent 𝕜 f} := by
  have hg : ContinuousOn (fun f : ι → E => gramSchmidt 𝕜 f i)
      {f | LinearIndependent 𝕜 f} := continuousOn_gramSchmidt i
  have hnorm : ContinuousOn (fun f : ι → E => (‖gramSchmidt 𝕜 f i‖ : 𝕜))
      {f | LinearIndependent 𝕜 f} := RCLike.continuous_ofReal.comp_continuousOn hg.norm
  have hscalar : ContinuousOn (fun f : ι → E => (‖gramSchmidt 𝕜 f i‖ : 𝕜)⁻¹)
      {f | LinearIndependent 𝕜 f} := hnorm.inv₀ fun f hf => by
        simpa only [ne_eq, RCLike.ofReal_eq_zero, norm_eq_zero] using gramSchmidt_ne_zero i hf
  exact hscalar.smul hg

/-- Gram–Schmidt orthonormalization preserves each initial span of a finite basis. -/
theorem gramSchmidtOrthonormalBasis_flag [FiniteDimensional 𝕜 E] {n : ℕ}
    (b : Module.Basis (Fin n) 𝕜 E) (j : Fin (n + 1)) :
    (gramSchmidtOrthonormalBasis (Module.finrank_eq_card_basis b) b).toBasis.flag j = b.flag j := by
  let hdim := Module.finrank_eq_card_basis b
  let o := gramSchmidtOrthonormalBasis hdim b
  change o.toBasis.flag j = b.flag j
  have ho : (fun i => o i) = gramSchmidtNormed 𝕜 b := by
    funext i
    exact gramSchmidtOrthonormalBasis_apply hdim
      ((gramSchmidtNormed_linearIndependent b.linearIndependent).ne_zero i)
  by_cases hj : j.val = n
  · have heq : j = Fin.last n := Fin.ext hj
    rw [heq, Module.Basis.flag_last, Module.Basis.flag_last]
  · let c : Fin n := ⟨j.val, by omega⟩
    change Submodule.span 𝕜 ((fun i => o i) '' Set.Iio c) =
      Submodule.span 𝕜 ((fun i => b i) '' Set.Iio c)
    rw [ho, span_gramSchmidtNormed, span_gramSchmidt_Iio]

end InnerProductSpace
