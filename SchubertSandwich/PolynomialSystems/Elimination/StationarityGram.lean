import SchubertSandwich.PolynomialSystems.Elimination.DirectionalDerivative
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # The stationarity Gram determinant on active polynomial constraints -/

namespace PolynomialSystems

open MvPolynomial Matrix Filter Set Topology
open scoped Classical

variable {σ ι : Type*} [Fintype σ]

/-- Joint nonnegativity of the named constraints. -/
def polynomialFeasibleSet (g : ι → MvPolynomial σ ℝ) (S : Finset ι) : Set (σ → ℝ) :=
  {x | ∀ i ∈ S, 0 ≤ aeval x (g i)}

/-- The active rows consist of the partial derivatives of the objective and of the
constraints whose values are zero. -/
noncomputable def activeGradientMatrix (f : MvPolynomial σ ℝ) (g : ι → MvPolynomial σ ℝ)
    (D : Finset ι) (x : σ → ℝ) : Matrix (Option {i // i ∈ D}) σ ℝ :=
  Matrix.of fun row j => aeval x (pderiv j (row.elim f (fun i => g i.val)))

/-- At a local minimum, the objective and the active constraint gradients have
zero Gram determinant. A nonsingular Gram matrix would supply a direction that
decreases the objective and strictly increases every active constraint. -/
theorem activeGradient_gram_det_eq_zero (f : MvPolynomial σ ℝ)
    (g : ι → MvPolynomial σ ℝ) (S : Finset ι) (x : σ → ℝ)
    (hx : x ∈ polynomialFeasibleSet g S)
    (hmin : IsLocalMinOn (fun z => aeval z f) (polynomialFeasibleSet g S) x) :
    let D := S.filter (fun i => aeval x (g i) = 0)
    let M := activeGradientMatrix f g D x
    (M * M.transpose).det = 0 := by
  classical
  let D := S.filter (fun i => aeval x (g i) = 0)
  let M := activeGradientMatrix f g D x
  let G := M * M.transpose
  change G.det = 0
  by_contra hG
  let b : Option {i // i ∈ D} → ℝ := fun j => j.elim (-1) (fun _ => 1)
  let v := M.transpose *ᵥ (G⁻¹ *ᵥ b)
  have hMv : M *ᵥ v = b := by
    change M *ᵥ (M.transpose *ᵥ (G⁻¹ *ᵥ b)) = b
    rw [Matrix.mulVec_mulVec, show M * M.transpose = G from rfl, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hG), Matrix.one_mulVec]
  have hrow (j : Option {i // i ∈ D}) :
      evalDerivative (j.elim f (fun i => g i.val)) x v = b j := by
    rw [evalDerivative_apply]
    exact congrFun hMv j
  have hfneg : evalDerivative f x v < 0 := by
    rw [show evalDerivative f x v = -1 from hrow none]
    norm_num
  let L : ℝ → (σ → ℝ) := fun t => x + t • v
  have hL : Tendsto L (𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have hc : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
    simpa only [L, zero_smul, add_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hfeas : ∀ᶠ t in 𝓝[>] (0 : ℝ), L t ∈ polynomialFeasibleSet g S := by
    apply (Filter.eventually_all_finset S).2
    intro i hi
    by_cases hz : aeval x (g i) = 0
    · have hd : i ∈ D := Finset.mem_filter.mpr ⟨hi, hz⟩
      have hv : 0 < evalDerivative (g i) x v := by
        rw [show evalDerivative (g i) x v = 1 from hrow (some ⟨i, hd⟩)]
        norm_num
      filter_upwards [eventually_aeval_line_gt (g i) x v hv] with t ht
      exact (hz ▸ ht).le
    · have hp : 0 < aeval x (g i) := lt_of_le_of_ne (hx i hi) (Ne.symm hz)
      have hc : ContinuousAt (fun z : σ → ℝ => aeval z (g i)) x :=
        (aeval_hasStrictFDerivAt (g i) x).continuousAt
      filter_upwards [(hc.tendsto.comp hL).eventually (Ioi_mem_nhds hp)] with t ht
      exact ht.le
  have htoward := tendsto_nhdsWithin_iff.mpr ⟨hL, hfeas⟩
  have hlocal : ∀ᶠ t in 𝓝[>] (0 : ℝ), aeval x f ≤ aeval (L t) f := htoward.eventually hmin
  have hdrop := eventually_aeval_line_lt f x v hfneg
  obtain ⟨t, ht, ht'⟩ := (hlocal.and hdrop).exists
  exact ht'.not_ge ht

end PolynomialSystems
