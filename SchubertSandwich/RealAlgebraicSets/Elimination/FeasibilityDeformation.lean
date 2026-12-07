import SchubertSandwich.PolynomialSystems.Elimination.MomentObjective
import SchubertSandwich.PolynomialSystems.Elimination.PolynomialSystemLine
import SchubertSandwich.RealAlgebraicSets.Elimination.FeasibleComponents
import SchubertSandwich.RealAlgebraicSets.Elimination.ComponentMinimaLimits
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Limits of local minima under the diagonal feasibility deformation -/

namespace PolynomialSystems

open MvPolynomial Set Filter Topology
open scoped Classical

variable {ι : Type*} {n : ℕ}

/-- A parameter value interpolates between a constraint and its diagonal moment form. -/
noncomputable def deformedConstraint (g : ι → MvPolynomial (Fin n) ℝ) (a : ι → ℝ)
    (d : ℕ) (e : ℝ) (i : ι) : MvPolynomial (Fin n) ℝ :=
  specializePolynomial e (polynomialLine (g i) (diagonalMomentConstraint d (a i)))

/-- The constraint is an affine mixture at each point. -/
theorem aeval_deformedConstraint (g : ι → MvPolynomial (Fin n) ℝ) (a : ι → ℝ)
    (d : ℕ) (e : ℝ) (i : ι) (x : Fin n → ℝ) :
    aeval x (deformedConstraint g a d e i) =
      (1 - e) * aeval x (g i) + e * aeval x (diagonalMomentConstraint d (a i)) := by
  simp only [deformedConstraint, specializePolynomial_line, map_add, map_mul, map_sub,
    aeval_C, Algebra.algebraMap_self_apply]
  ring

/-- For parameters between zero and one the feasible sets increase with the parameter. -/
theorem deformedFeasibleSet_mono (g : ι → MvPolynomial (Fin n) ℝ) (a : ι → ℝ)
    (d : ℕ) (hd : Even d) (ha : ∀ i, 0 ≤ a i) (S : Finset ι) {e e' : ℝ}
    (he : 0 ≤ e) (he' : e' ≤ 1) (hle : e ≤ e') :
    polynomialFeasibleSet (deformedConstraint g a d e) S ⊆
      polynomialFeasibleSet (deformedConstraint g a d e') S := by
  intro x hx i hi
  have hp : 0 ≤ aeval x (deformedConstraint g a d e i) := hx i hi
  rw [aeval_deformedConstraint] at hp ⊢
  have hdiag := one_le_aeval_diagonalMomentConstraint hd (ha i) x
  by_cases h : 0 ≤ aeval x (g i)
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr he') h)
      (mul_nonneg (he.trans hle) (zero_le_one.trans hdiag))
  · let z := aeval x (g i)
    let u := aeval x (diagonalMomentConstraint d (a i))
    have hu : 0 ≤ u - z := sub_nonneg.mpr ((lt_of_not_ge h).le.trans (zero_le_one.trans hdiag))
    have hdiff := mul_le_mul_of_nonneg_right hle hu
    change 0 ≤ (1 - e) * z + e * u at hp
    change 0 ≤ (1 - e') * z + e' * u
    linarith

private theorem isClosed_feasible (g : ι → MvPolynomial (Fin n) ℝ) (S : Finset ι) :
    IsClosed (polynomialFeasibleSet g S) := by
  have hset : polynomialFeasibleSet g S = ⋂ i : {i // i ∈ S}, {x | 0 ≤ aeval x (g i.val)} := by
    ext x
    simp [polynomialFeasibleSet]
  rw [hset]
  apply isClosed_iInter
  intro i
  exact isClosed_le continuous_const
    (continuous_iff_continuousAt.mpr fun x => (aeval_hasStrictFDerivAt _ x).continuousAt)

private theorem finite_feasible_sublevel (g : ι → MvPolynomial (Fin n) ℝ) (S : Finset ι)
    (f : MvPolynomial (Fin n) ℝ) (b : ℝ) :
    Finite (ConnectedComponents ((polynomialFeasibleSet g S ∩
      {x | aeval x f ≤ b}) : Set (Fin n → ℝ))) := by
  let G : Option ι → MvPolynomial (Fin n) ℝ := fun i => i.elim (C b - f) g
  let A := insert none (S.image some)
  have he : polynomialFeasibleSet G A = polynomialFeasibleSet g S ∩ {x | aeval x f ≤ b} := by
    ext x
    constructor
    · intro hx
      refine ⟨fun i hi => hx (some i) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some
        hi)), ?_⟩
      have h := hx none (Finset.mem_insert_self _ _)
      change 0 ≤ aeval x (C b - f) at h
      change aeval x f ≤ b
      simpa only [map_sub, aeval_C, Algebra.algebraMap_self_apply, sub_nonneg] using h
    · rintro ⟨hx, hf⟩ i hi
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · change 0 ≤ aeval x (C b - f)
        change aeval x f ≤ b at hf
        simpa only [map_sub, aeval_C, Algebra.algebraMap_self_apply, sub_nonneg] using hf
      · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi'
        exact hx j hj
  rw [← he]
  exact finite_feasibleComponents G A

/-- Local minima of the deformed optimization problems approach every initial component. -/
theorem exists_deformation_limit_of_localMinima (g : ι → MvPolynomial (Fin n) ℝ)
    (a : ι → ℝ) (d : ℕ) (hd : Even d) (ha : ∀ i, 0 ≤ a i) (S : Finset ι)
    (t : ℕ → ℝ) (ht0 : ∀ j, 0 ≤ t j) (ht1 : ∀ j, t j ≤ 1)
    (htAnti : Antitone t) (ht : Tendsto t atTop (𝓝 0))
    (f : MvPolynomial (Fin n) ℝ) (hcompact : ∀ b : ℝ, IsCompact {x | aeval x f ≤ b})
    {x : Fin n → ℝ} (hx : x ∈ polynomialFeasibleSet g S) :
    ∃ y ∈ connectedComponentIn (polynomialFeasibleSet g S) x,
      ∃ (u : ℕ → Fin n → ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto u atTop (𝓝 y) ∧
        ∀ j, let T := polynomialFeasibleSet (deformedConstraint g a d (t (φ j))) S
          u j ∈ T ∧ IsLocalMinOn (fun z => aeval z f) T (u j) := by
  let F := fun j => polynomialFeasibleSet (deformedConstraint g a d (t j)) S
  have hclosed (j : ℕ) : IsClosed (F j) := isClosed_feasible _ _
  have hmono : Antitone F := fun j k hjk =>
    deformedFeasibleSet_mono g a d hd ha S (ht0 k) (ht1 j) (htAnti hjk)
  have hlimit : (⋂ j, F j) ⊆ polynomialFeasibleSet g S := by
    intro z hz i hi
    have hge (j : ℕ) : 0 ≤ aeval z (deformedConstraint g a d (t j) i) := (mem_iInter.mp hz j) i hi
    have hlim : Tendsto (fun j => aeval z (deformedConstraint g a d (t j) i)) atTop
        (𝓝 (aeval z (g i))) := by
      have hOne : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      have h := ((hOne.sub ht).mul_const (aeval z (g i))).add
        (ht.mul_const (aeval z (diagonalMomentConstraint d (a i))))
      simpa only [aeval_deformedConstraint, sub_zero, one_mul, zero_mul, add_zero] using h
    exact isClosed_Ici.mem_of_tendsto hlim (Eventually.of_forall hge)
  have hx' (j : ℕ) : x ∈ F j := by
    have h0 : x ∈ polynomialFeasibleSet (deformedConstraint g a d 0) S := by
      simpa only [polynomialFeasibleSet, deformedConstraint, specializePolynomial_line_zero] using
        hx
    exact deformedFeasibleSet_mono g a d hd ha S le_rfl (ht1 j) (ht0 j) h0
  have hf : Continuous (fun x : Fin n → ℝ => aeval x f) :=
    continuous_iff_continuousAt.mpr fun x => (aeval_hasStrictFDerivAt _ x).continuousAt
  let b := aeval x f + 1
  exact exists_component_limit_of_localMinima F _ hclosed hmono hlimit _ hf b (hcompact b)
    (fun j => finite_feasible_sublevel _ S f b) hx' (lt_add_of_pos_right _ zero_lt_one)

end PolynomialSystems
