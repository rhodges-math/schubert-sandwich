import SchubertSandwich.CubeCovers.Affine
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting

/-! # Roots certified by affine cores

The Newton map associated with a fixed invertible linear approximation contracts on a convex
cube when the derivative is sufficiently close to that approximation. An affine enclosure makes
the core condition a strict self-mapping condition, yielding one interior root.
-/

namespace CubeCovers

open Set Metric

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Newton iteration with a fixed invertible linear approximation. -/
def newtonMap (F₀ : E → F) (A : E ≃L[ℝ] F) (t : F) (x : E) : E :=
  x - A.symm (F₀ x - t)

/-- The fixed points of the Newton map are precisely the preimages of the target. -/
theorem newtonMap_eq_self_iff (F₀ : E → F) (A : E ≃L[ℝ] F) (t : F) (x : E) :
    newtonMap F₀ A t x = x ↔ F₀ x = t := by
  rw [newtonMap, sub_eq_self, ← A.symm.map_zero, A.symm.injective.eq_iff, sub_eq_zero]

/-- The Newton displacement from the affine inverse is the transformed affine error. -/
theorem newtonMap_sub_affine (F₀ : E → F) (A : E ≃L[ℝ] F) (t f : F) (q x : E) :
    newtonMap F₀ A t x - (q + A.symm (t - f)) =
      -A.symm (F₀ x - f - A (x - q)) := by
  simp only [newtonMap, map_sub, A.symm_apply_apply]
  abel

/-- An affine error bound controls the Newton displacement from the affine inverse. -/
theorem norm_newtonMap_sub_affine_le {F₀ : E → F} {A : E ≃L[ℝ] F}
    {t f : F} {q x : E} {e : ℝ} (herror : ‖F₀ x - f - A (x - q)‖ ≤ e) :
    ‖newtonMap F₀ A t x - (q + A.symm (t - f))‖ ≤
      ‖A.symm.toContinuousLinearMap‖ * e := by
  rw [newtonMap_sub_affine, norm_neg]
  exact A.symm.toContinuousLinearMap.le_opNorm_of_le herror

/-- Every core target sends the closed source ball into its open interior under Newton iteration. -/
theorem newtonMap_mapsTo_ball {F₀ : E → F} {A : E ≃L[ℝ] F} {f t : F}
    {q : E} {r e : ℝ} (he : 0 ≤ e) (ht : t ∈ innerSet f A r e)
    (herror : ∀ x ∈ closedBall q r, ‖F₀ x - f - A (x - q)‖ ≤ e) :
    MapsTo (newtonMap F₀ A t) (closedBall q r) (ball q r) := by
  intro x hx
  rw [mem_ball, dist_eq_norm]
  have herror' := norm_newtonMap_sub_affine_le (t := t) (herror x hx)
  have hmargin := mem_innerSet_iff.mp ht
  have hnonneg : 0 ≤ ‖A.symm.toContinuousLinearMap‖ * e := mul_nonneg (norm_nonneg _) he
  calc
    ‖newtonMap F₀ A t x - q‖ ≤
        ‖newtonMap F₀ A t x - (q + A.symm (t - f))‖ + ‖A.symm (t - f)‖ := by
      convert norm_add_le (newtonMap F₀ A t x - (q + A.symm (t - f)))
        (A.symm (t - f)) using 1
      congr 1
      abel
    _ ≤ ‖A.symm.toContinuousLinearMap‖ * e + ‖A.symm (t - f)‖ :=
      add_le_add herror' le_rfl
    _ < r := by nlinarith

/-- A uniform derivative error on a convex set controls the Newton Lipschitz constant. -/
theorem norm_newtonMap_sub_le {F₀ : E → F} {A : E ≃L[ℝ] F}
    {t : F} {s : Set E} {C : ℝ} (hs : Convex ℝ s)
    (hdiff : ∀ x ∈ s, DifferentiableAt ℝ F₀ x)
    (hderiv : ∀ x ∈ s, ‖fderiv ℝ F₀ x - A.toContinuousLinearMap‖ ≤ C)
    {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖newtonMap F₀ A t y - newtonMap F₀ A t x‖ ≤
      ‖A.symm.toContinuousLinearMap‖ * C * ‖y - x‖ := by
  have herror := hs.norm_image_sub_le_of_norm_fderiv_le' hdiff hderiv hx hy
  have heq : newtonMap F₀ A t y - newtonMap F₀ A t x =
      -A.symm (F₀ y - F₀ x - A (y - x)) := by
    simp only [newtonMap, map_sub, A.symm_apply_apply]
    abel
  rw [heq, norm_neg]
  exact (A.symm.toContinuousLinearMap.le_opNorm_of_le herror).trans_eq (mul_assoc _ _ _).symm

/-- A strict Newton Lipschitz bound makes the original map injective on its source set. -/
theorem injOn_of_newtonMap_bound {F₀ : E → F} {A : E ≃L[ℝ] F}
    {t : F} {s : Set E} {κ : ℝ} (hκ : κ < 1)
    (hbound : ∀ x ∈ s, ∀ y ∈ s,
      ‖newtonMap F₀ A t x - newtonMap F₀ A t y‖ ≤ κ * ‖x - y‖) :
    InjOn F₀ s := by
  intro x hx y hy hxy
  have h := hbound x hx y hy
  have heq : newtonMap F₀ A t x - newtonMap F₀ A t y = x - y := by
    simp only [newtonMap, hxy]
    abel
  rw [heq] at h
  have hzero : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

/-- A contracting Newton map with a strict self-map has one root in the source interior. -/
theorem exists_unique_root_in_ball [CompleteSpace E] {F₀ : E → F} {A : E ≃L[ℝ] F}
    {q : E} {t : F} {r : ℝ} {κ : NNReal} (hr : 0 ≤ r) (hκ : κ < 1)
    (hmap : MapsTo (newtonMap F₀ A t) (closedBall q r) (ball q r))
    (hlip : LipschitzOnWith κ (newtonMap F₀ A t) (closedBall q r)) :
    ∃ x ∈ ball q r, F₀ x = t ∧ ∀ y ∈ closedBall q r, F₀ y = t → y = x := by
  have hclosed : MapsTo (newtonMap F₀ A t) (closedBall q r) (closedBall q r) :=
    fun x hx => ball_subset_closedBall (hmap hx)
  have hcontract : ContractingWith κ
      (hclosed.restrict (newtonMap F₀ A t) (closedBall q r) (closedBall q r)) :=
    ⟨hκ, hlip.mapsToRestrict hclosed⟩
  obtain ⟨x, hx, hfixed, _, _⟩ := hcontract.exists_fixedPoint' isClosed_closedBall.isComplete
    hclosed (mem_closedBall_self hr) (edist_ne_top q (newtonMap F₀ A t q))
  have hroot : F₀ x = t := (newtonMap_eq_self_iff F₀ A t x).mp hfixed
  refine ⟨x, ?_, hroot, ?_⟩
  · rw [← hfixed]
    exact hmap hx
  · intro y hy hyt
    have hinj : InjOn F₀ (closedBall q r) :=
      injOn_of_newtonMap_bound (F₀ := F₀) (A := A) (t := t) (κ := κ)
        (by exact_mod_cast hκ) (lipschitzOnWith_iff_norm_sub_le.mp hlip)
    exact hinj hy hx (hyt.trans hroot.symm)

/-- Derivative control and an affine enclosure certify exactly one interior preimage of a core. -/
theorem exists_unique_preimage_of_inner [CompleteSpace E] {F₀ : E → F}
    {A : E ≃L[ℝ] F} {q : E} {f t : F} {r e C : ℝ}
    (hr : 0 ≤ r) (he : 0 ≤ e) (hC : 0 ≤ C)
    (hdiff : ∀ x ∈ closedBall q r, DifferentiableAt ℝ F₀ x)
    (hderiv : ∀ x ∈ closedBall q r,
      ‖fderiv ℝ F₀ x - A.toContinuousLinearMap‖ ≤ C)
    (hcondition : ‖A.symm.toContinuousLinearMap‖ * C < 1)
    (herror : ∀ x ∈ closedBall q r, ‖F₀ x - f - A (x - q)‖ ≤ e)
    (ht : t ∈ innerSet f A r e) :
    ∃ x ∈ ball q r, F₀ x = t ∧ ∀ y ∈ closedBall q r, F₀ y = t → y = x := by
  let κ : NNReal := ⟨‖A.symm.toContinuousLinearMap‖ * C, mul_nonneg (norm_nonneg _) hC⟩
  have hκ : κ < 1 := hcondition
  have hlip : LipschitzOnWith κ (newtonMap F₀ A t) (closedBall q r) := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    intro x hx y hy
    exact norm_newtonMap_sub_le (convex_closedBall q r) hdiff hderiv hy hx
  exact exists_unique_root_in_ball hr hκ (newtonMap_mapsTo_ball he ht herror) hlip


end CubeCovers
