import SchubertSandwich.RealAlgebraicSets.RoadmapProof.CurveALimit
import SchubertSandwich.RealAlgebraicSets.Roadmaps.BasicSublevelCriticalMinima
import SchubertSandwich.RealAlgebraicSets.Roadmaps.FiniteDefinableComponents
import SchubertSandwich.RealAlgebraicSets.Roadmaps.DefinableParameterFamilies
import SchubertSandwich.RealAlgebraicSets.Roadmaps.CompactComponentComparison
import SchubertSandwich.RealAlgebraicSets.Roadmaps.BoxTopology

/-! # A polar point over every component of a fiber

The standard part of a closed bounded definable component of the deformation stays connected and
lies in the original fiber. A minimum of the first coordinate on that component is a polar point.
This gives the pointwise property CS1 of the BPR construction.
-/

namespace RealAlgebraicSets.RoadmapProof

open Set MvPolynomial PolynomialSystems RealAlgebraicSets

attribute [local instance] isRealClosed_real

variable {k : ℕ}

private theorem curveA_isCompact_of_closed_bounded {n : ℕ} {S : Set (Fin n → ℝ)} (hS : IsClosed S)
    {r : ℝ} (hr : 0 ≤ r) (hb : ∀ x ∈ S, ∀ i, |x i| ≤ r) : IsCompact S := by
  refine Metric.isCompact_of_isClosed_isBounded hS ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨r, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg hr).2 fun i => by
    simpa [Real.norm_eq_abs] using hb x hx i

/-- **Pointwise CS1.** For a bounded real hypersurface `V = Z(p) ⊂ ℝ^(k+2)`,
a real `s` and
a point `x` of the fiber over `s`, some bounded polar point of the deformed fiber at the parameter
`ι s` has its standard part in the connected component of `x` in the real fiber. -/
theorem exists_polar_limit_in_component (p : MvPolynomial (Fin (k + 2)) ℝ) {r : ℝ}
    (hV : ∀ x : Fin (k + 2) → ℝ, eval x p = 0 → ∀ i, |x i| ≤ r)
    (s : ℝ) (x : Fin (k + 1) → ℝ) (hx : eval (Fin.cons s x) p = 0) :
    let d' := 2 * p.totalDegree + 4
    let M₀ := (k + 1) * (r ^ d' + r ^ 2) + 1
    ∃ z : Fin (k + 1) → boundedInfinitesimalSubring ℝ,
      (∀ j, eval₂Hom (Polynomial.evalRingHom (infinitesimalFieldConstant ℝ s)) (fun i => (z i).val)
        (curvePolarRows p M₀ d' j) = 0) ∧
      (fun i => infinitesimalStandardPart hasQuadraticFactors_real (z i)) ∈
        connectedComponentIn {y : Fin (k + 1) → ℝ | eval (Fin.cons s y) p = 0} x := by
  intro d' M₀
  let ι := infinitesimalFieldConstant ℝ
  have hι := infinitesimalFieldConstant_strictMono ℝ
  have hQ := hasQuadraticFactors_real
  have hQE := hasQuadraticFactors_infinitesimalField hQ
  let Vs := {y : Fin (k + 1) → ℝ | eval (Fin.cons s y) p = 0}
  let F := deformedFiber p M₀ d' s
  let D := fiberDeformation p M₀ d' s
  have heven : Even d' := ⟨p.totalDegree + 2, by omega⟩
  have hd1 : 1 ≤ d' := by omega
  have hr0 : 0 ≤ r := (abs_nonneg _).trans (hV _ hx 0)
  have hM0 : 0 ≤ M₀ := by positivity
  have hM : (k + 1) * (r ^ d' + r ^ 2) < M₀ := lt_add_one _
  -- the deformed hypersurface as a basic set (A4a, A4d)
  let Pz : Fin 1 → MvPolynomial (Fin (k + 1)) (InfinitesimalField ℝ) := ![F]
  let Qz : Fin 0 → MvPolynomial (Fin (k + 1)) (InfinitesimalField ℝ) := Fin.elim0
  have hmem : ∀ z, z ∈ basicPolynomialPoints Pz Qz ↔ eval z D = 0 := by
    intro z
    simp only [basicPolynomialPoints, mem_ofPred_eq, Fin.forall_fin_one, IsEmpty.forall_iff,
      and_true, Pz, Matrix.cons_val_zero]
    exact eval_deformedFiber_eq_zero_iff p M₀ d' s z
  have hbd : ∀ z ∈ basicPolynomialPoints Pz Qz, ∀ i, |z i| ≤ ι (M₀ + 1) := fun z hz i =>
    abs_le_of_fiberDeformation_eq_zero p hM0 heven hd1 s z ((hmem z).1 hz) i
  obtain ⟨S, hS⟩ := exists_definable_basicPolynomialPoints Pz Qz
  have hSD : S.points = {z | eval z D = 0} := by rw [hS]; ext z; exact hmem z
  -- A4c: a zero of the deformation with standard part `x`
  obtain ⟨z₀, hz₀S, hz₀near⟩ := mem_standardPartImage_fiberDeformation p hV heven hM s x hx S hSD
  -- A4d: the component `Z'` through `z₀` and its standard part
  obtain ⟨m, C, hC, -, hcover⟩ := exists_finite_definable_component_cover hQE S
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 (hcover ▸ hz₀S : z₀ ∈ ⋃ i, (C i).points)
  let Z' := C i₀
  have hZ' : IsDefinableComponent S.points Z'.points := hC i₀
  have hZ'D : ∀ z ∈ Z'.points, eval z D = 0 := fun z hz => by
    have h := hZ'.1 hz
    rw [hSD] at h
    exact h
  have hZ'bd : ∀ z ∈ Z'.points, ∀ i, |z i| ≤ ι (M₀ + 1) := fun z hz => hbd z ((hmem z).2 (hZ'D z
    hz))
  obtain ⟨P, hP, hPclosed, hPconn⟩ := exists_definable_standardPart_limit hQ Z'
  have hPconn' : IsDefinablyConnected P.points :=
    hPconn hZ'.2.1 (M₀ + 1) (by positivity) hZ'bd
  have hPsub : P.points ⊆ Vs := hP ▸ standardPartImage_subset_fiber p M₀ d' s Z'.points hZ'D
  have hxP : x ∈ P.points := hP ▸ ⟨z₀, hi₀, hz₀near⟩
  have hPcl : IsClosed P.points := by
    apply isClosed_of_closure_subset
    rw [← boxClosure_eq_closure]
    exact hPclosed
  have hPcpt : IsCompact P.points := curveA_isCompact_of_closed_bounded hPcl hr0 fun y hy i => by
    simpa using hV _ (hPsub hy) i.succ
  have hPcc : P.points ⊆ connectedComponentIn Vs x :=
    (connected_of_compact_definablyConnected hPcpt
      hPconn').isPreconnected.subset_connectedComponentIn
      hxP hPsub
  -- A4e: a critical minimizer of the first coordinate on `Z'`
  have hlt : ι (M₀ + 1) < ι (M₀ + 2) := hι (by linarith)
  have hlevel : basicPolynomialPoints Pz Qz ∩ (fun y => eval y (X 0)) ⁻¹' Iic (ι (M₀ + 2)) =
      basicPolynomialPoints Pz Qz := by
    refine Set.inter_eq_left.mpr fun z hz => ?_
    simp only [mem_preimage, mem_Iic, eval_X]
    exact ((le_abs_self _).trans (hbd z hz 0)).trans hlt.le
  have hB : IsDefinableComponent
      (basicPolynomialPoints Pz Qz ∩ (fun y => eval y (X 0)) ⁻¹' Iic (ι (M₀ + 2))) Z'.points := by
    rw [hlevel, ← hS]
    exact hZ'
  have hb : ∃ R > 0, ∀ z ∈ basicPolynomialPoints Pz Qz, ∀ i, |z i| < R :=
    ⟨ι (M₀ + 2), by simpa using hι (by positivity : (0 : ℝ) < M₀ + 2),
      fun z hz i => (hbd z hz i).trans_lt hlt⟩
  obtain ⟨y, hyZ, -, hcrit⟩ :=
    exists_closedSublevel_critical_min hQE ι hι Pz Qz (X 0) (ι (M₀ + 2)) Z' hb hB
  -- A4f: the minimizer is a polar point
  have hder := pderiv_succ_zero_of_not_regular F y hcrit
  have hyF : eval y F = 0 := (eval_deformedFiber_eq_zero_iff p M₀ d' s y).2 (hZ'D y hyZ)
  let z (i : Fin (k + 1)) : boundedInfinitesimalSubring ℝ :=
    ⟨y i, ⟨M₀ + 1, by positivity, hZ'bd y hyZ i⟩⟩
  refine ⟨z, fun j => ?_, hPcc ?_⟩
  · rw [eval_curvePolarRows]
    change eval y (deformedRows p M₀ d' s j) = 0
    refine Fin.cases ?_ (fun j => ?_) j
    · simpa only [deformedRows, Fin.cons_zero] using hyF
    · simpa only [deformedRows, Fin.cons_succ] using hder j
  · rw [hP]
    exact ⟨y, hyZ, fun i b hb => infinitesimalStandardPart_spec hQ (z i) b hb⟩

/-- **Pointwise CS1 with equations.** The polar point above can be taken with its standard part on the
real coordinate equations of the standard parts of polar points, which do not depend on `s` or `x`. -/
theorem exists_polar_limit_with_equations (p : MvPolynomial (Fin (k + 2)) ℝ) {r : ℝ}
    (hV : ∀ x : Fin (k + 2) → ℝ, eval x p = 0 → ∀ i, |x i| ≤ r) :
    let d' := 2 * p.totalDegree + 4
    let N := ∏ j : Fin (k + 1), polarExponents k d' j
    ∃ E : Fin (k + 1) → Polynomial (Polynomial ℝ), (∀ i, E i ≠ 0 ∧ (E i).natDegree ≤ N ∧
      (Polynomial.Bivariate.swap (E i)).natDegree ≤
        N * ((p ^ 2).totalDegree * (1 + ∑ j : Fin (k + 1), (polarExponents k d' j - 1)))) ∧
      ∀ (s : ℝ) (x : Fin (k + 1) → ℝ), eval (Fin.cons s x) p = 0 →
        ∃ y ∈ connectedComponentIn {y : Fin (k + 1) → ℝ | eval (Fin.cons s y) p = 0} x,
          ∀ i, (E i).evalEval s (y i) = 0 := by
  intro d' N
  obtain ⟨E, hE⟩ := exists_curve_polar_equations p ((k + 1) * (r ^ d' + r ^ 2) + 1)
  refine ⟨E, fun i => ⟨(hE i).1, (hE i).2.1, (hE i).2.2.1⟩, fun s x hx => ?_⟩
  obtain ⟨z, hz, hcc⟩ := exists_polar_limit_in_component p hV s x hx
  exact ⟨_, hcc, fun i => (hE i).2.2.2 s z hz⟩

end RealAlgebraicSets.RoadmapProof
