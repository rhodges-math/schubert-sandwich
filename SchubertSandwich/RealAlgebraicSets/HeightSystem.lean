import SchubertSandwich.PolynomialSystems.SimpleRoots
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Algebra.MvPolynomial.CommRing

/-! # Regular parameters for polynomial height equations

Subtracting a linear form and taking a level cuts out a perturbed sublevel set.
The height equations are the level equation and the partial derivatives in the
coordinates transverse to the height. Equal-dimensional Sard applies to the joint
map of the level and tilt parameters.
-/

namespace RealAlgebraicSets

open MvPolynomial PolynomialSystems MeasureTheory Set
open scoped Classical

variable {σ : Type*}

private theorem pderiv_totalDegree_le (g : MvPolynomial σ ℝ) (j : σ) :
    (pderiv j g).totalDegree ≤ g.totalDegree - 1 := by
  apply Finset.sup_le
  intro s hs
  have hcoeff : (pderiv j g).coeff s ≠ 0 := mem_support_iff.mp hs
  rw [coeff_pderiv] at hcoeff
  have hmain := le_totalDegree (p := g) (s := s + Finsupp.single j 1)
    (mem_support_iff.mpr (left_ne_zero_of_mul hcoeff))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_single_index (by rfl)] at hmain
  omega

variable [Fintype σ]

/-- A linear tilt only uses the coordinates transverse to the height. -/
noncomputable def linearTilt (i : σ) (a : σ → ℝ) : MvPolynomial σ ℝ :=
  ∑ j ∈ Finset.univ.erase i, C (a j) * X j

/-- Height-critical points lie in the prescribed level and have vanishing transverse partials. -/
noncomputable def heightSystem (g : MvPolynomial σ ℝ) (i : σ) (a : σ → ℝ) :
    σ → MvPolynomial σ ℝ :=
  fun j => if j = i then g - linearTilt i a - C (a i) else pderiv j g - C (a j)

private noncomputable def heightParameters (g : MvPolynomial σ ℝ) (i : σ) :
    σ → MvPolynomial σ ℝ :=
  fun j => if j = i then g - ∑ r ∈ Finset.univ.erase i, X r * pderiv r g else pderiv j g

/-- The level equation has the original degree bound. Each transverse equation has a bound one
smaller. -/
theorem heightSystem_degree_le (g : MvPolynomial σ ℝ) (i : σ) (a : σ → ℝ) {D : ℕ}
    (hD : 1 ≤ D) (hg : g.totalDegree ≤ D) :
    ∀ j, (heightSystem g i a j).totalDegree ≤ if j = i then D else D - 1 := by
  have htilt : (linearTilt i a).totalDegree ≤ 1 := by
    unfold linearTilt
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
    intro j _
    exact (totalDegree_mul _ _).trans (by simp)
  intro j
  by_cases hj : j = i
  · rw [heightSystem, ite_eq_left hj, ite_eq_left hj]
    refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
    exact (totalDegree_sub _ _).trans (max_le hg (htilt.trans hD))
  · rw [heightSystem, ite_eq_right hj, ite_eq_right hj]
    refine (totalDegree_sub _ _).trans (max_le ?_ (by simp))
    exact (pderiv_totalDegree_le g j).trans (Nat.sub_le_sub_right hg 1)

/-- Evaluation of a transverse linear tilt. -/
theorem aeval_linearTilt (i : σ) (a x : σ → ℝ) :
    aeval x (linearTilt i a) = ∑ j ∈ Finset.univ.erase i, a j * x j := by
  simp [linearTilt]

/-- In a transverse direction the tilt contributes the corresponding constant derivative. -/
theorem pderiv_linearTilt (i j : σ) (a : σ → ℝ) (hj : j ≠ i) :
    pderiv j (linearTilt i a) = C (a j) := by
  simp only [linearTilt, map_sum, pderiv_C_mul, pderiv_X]
  rw [Finset.sum_eq_single_of_mem j (by simp [hj])]
  · simp
  · intro r _ hr
    simp [Pi.single_eq_of_ne hr]
private theorem heightParameters_eval (g : MvPolynomial σ ℝ) (i : σ) (a x : σ → ℝ) :
    systemEval (heightParameters g i) x = a ↔ ∀ j, aeval x (heightSystem g i a j) = 0 := by
  have hlevel (h : ∀ j ≠ i, aeval x (pderiv j g) = a j) :
      systemEval (heightParameters g i) x i = aeval x g - aeval x (linearTilt i a) := by
    simp only [systemEval, heightParameters, ite_true, map_sub, map_sum, map_mul,
      aeval_X, aeval_linearTilt]
    congr 1
    exact Finset.sum_congr rfl (fun j hj => by rw [h j (Finset.ne_of_mem_erase hj), mul_comm])
  constructor
  · intro h j
    have hother (k : σ) (hk : k ≠ i) : aeval x (pderiv k g) = a k := by
      simpa only [systemEval, heightParameters, ite_eq_right hk] using congrFun h k
    by_cases hj : j = i
    · subst j
      have hi := congrFun h i
      rw [hlevel hother] at hi
      simp only [heightSystem, ite_true, map_sub, aeval_C, Algebra.algebraMap_self_apply]
      exact sub_eq_zero.mpr hi
    · simp only [heightSystem, ite_eq_right hj, map_sub, aeval_C, Algebra.algebraMap_self_apply]
      exact sub_eq_zero.mpr (hother j hj)
  · intro h
    have hother (k : σ) (hk : k ≠ i) : aeval x (pderiv k g) = a k := by
      simpa only [heightSystem, ite_eq_right hk, map_sub, aeval_C, Algebra.algebraMap_self_apply,
        sub_eq_zero] using h k
    funext j
    by_cases hj : j = i
    · subst j
      rw [hlevel hother]
      simpa only [heightSystem, ite_true, map_sub, aeval_C, Algebra.algebraMap_self_apply,
        sub_eq_zero] using h i
    · simpa only [systemEval, heightParameters, ite_eq_right hj] using hother j hj

private theorem parameterJacobian_eq {g : MvPolynomial σ ℝ} {i : σ} {a x : σ → ℝ}
    (hx : systemEval (heightParameters g i) x = a) :
    (systemJacobian (heightSystem g i a) x).det =
      (systemJacobian (heightParameters g i) x).det := by
  let P := systemJacobian (heightParameters g i) x
  have hrows : systemJacobian (heightSystem g i a) x = P.updateRow i
      (P i + ∑ j ∈ Finset.univ.erase i, x j • P j) := by
    ext j k
    by_cases hj : j = i
    · subst j
      rw [Matrix.updateRow_self]
      have hp (j : σ) (hj : j ∈ Finset.univ.erase i) : aeval x (pderiv j g) = a j := by
        simpa only [systemEval, heightParameters, ite_eq_right (Finset.ne_of_mem_erase hj)]
          using congrFun hx j
      have hr (j : σ) (hj : j ∈ Finset.univ.erase i) :
          P j k = aeval x (pderiv k (pderiv j g)) := by
        simp only [P, systemJacobian, Matrix.of_apply, heightParameters,
          ite_eq_right (Finset.ne_of_mem_erase hj)]
      have hl (j : σ) (hj : j ∈ Finset.univ.erase i) :
          aeval x (pderiv k (X j : MvPolynomial σ ℝ)) * aeval x (pderiv j g) =
            a j * aeval x (pderiv k (X j : MvPolynomial σ ℝ)) := by rw [hp j hj, mul_comm]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_congr rfl (fun j hj => by rw [hr j hj])]
      change aeval x (pderiv k (heightSystem g i a i)) =
        aeval x (pderiv k (heightParameters g i i)) +
          ∑ j ∈ Finset.univ.erase i, x j * aeval x (pderiv k (pderiv j g))
      simp only [heightSystem, heightParameters, ite_true, map_sub, pderiv_C, map_zero,
        sub_zero, linearTilt, map_sum, map_mul, aeval_C, Algebra.algebraMap_self_apply,
        pderiv_mul, map_add, aeval_X, Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl hl]
      simp only [zero_mul, Finset.sum_const_zero]
      ring
    · rw [Matrix.updateRow_ne hj]
      simp only [P, systemJacobian, Matrix.of_apply, heightSystem, heightParameters,
        ite_eq_right hj, map_sub, pderiv_C, sub_zero]
  rw [hrows]
  simpa using (Matrix.det_updateRow_sum_aux P (Finset.univ.erase i) (Finset.notMem_erase i _)
    (fun j => x j) (a := (1 : ℝ)))
/-- In any nonempty open set of levels and tilts there are parameters at which every height
equation has a simple root whenever it has a root. -/
theorem exists_regular_heightParameters (g : MvPolynomial σ ℝ) (i : σ)
    {U : Set (σ → ℝ)} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ a ∈ U, ∀ x, (∀ j, aeval x (heightSystem g i a j) = 0) →
      IsSimpleRoot (heightSystem g i a) x := by
  let P := heightParameters g i
  let J := fun x => (Matrix.mulVecLin (systemJacobian P x)).toContinuousLinearMap
  let Z : Set (σ → ℝ) := {x | (systemJacobian P x).det = 0}
  have hnull : volume (systemEval P '' Z) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume (f' := J)
    · exact fun x _ => (system_hasStrictFDerivAt P x).hasFDerivAt.hasFDerivWithinAt
    · intro x hx
      change LinearMap.det (Matrix.mulVecLin (systemJacobian P x)) = 0
      change (systemJacobian P x).det = 0 at hx
      simpa only [← Matrix.toLin'_apply', LinearMap.det_toLin'] using hx
  have hnot : ¬ U ⊆ systemEval P '' Z :=
    fun h => (ne_of_gt (hU.measure_pos volume hne)) (measure_mono_null h hnull)
  obtain ⟨a, ha, hagood⟩ := not_subset.mp hnot
  refine ⟨a, ha, fun x hx => ⟨hx, ?_⟩⟩
  have heq := (heightParameters_eval g i a x).mpr hx
  rw [parameterJacobian_eq heq]
  exact fun h => hagood ⟨x, h, heq⟩

end RealAlgebraicSets
