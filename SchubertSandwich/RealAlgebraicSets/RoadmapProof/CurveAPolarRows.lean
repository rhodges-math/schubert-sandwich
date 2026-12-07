import SchubertSandwich.RealAlgebraicSets.RoadmapProof.CurveDesignPolar
import SchubertSandwich.RealAlgebraicSets.Roadmaps.FinitePolarSampling

/-! # The polar system of a deformed fiber

The normalized sampling pencil over the infinitesimal field is the sampling deformation of the
squared fiber polynomial divided by the infinitesimal parameter. This is the fiber deformation of
BPR, Notation 12.46 and Algorithm 15.2, Step 1.
-/

namespace RealAlgebraicSets.RoadmapProof

open Set MvPolynomial PolynomialSystems RealAlgebraicSets

attribute [local instance] isRealClosed_real

variable {k : ℕ}

/-- The polynomial of the fiber of `p` over the value `s` of the first coordinate. -/
noncomputable def fiberPolynomial (p : MvPolynomial (Fin (k + 2)) ℝ) (s : ℝ) :
    MvPolynomial (Fin (k + 1)) ℝ :=
  MvPolynomial.map (Polynomial.evalRingHom s) (firstCoordinateAsParameter p)

/-- Evaluate the specialized fiber equation in the remaining coordinates. -/
theorem eval_fiberPolynomial (p : MvPolynomial (Fin (k + 2)) ℝ) (s : ℝ) (y : Fin (k + 1) → ℝ) :
    eval y (fiberPolynomial p s) = eval (Fin.cons s y) p := by
  rw [fiberPolynomial, eval_map]
  exact eval_firstCoordinateAsParameter s y p

/-- **Polar rows.** The polar rows of the curve segments, with the first coordinate as a parameter:
row `0` is the deformed equation, row `j + 1` its derivative in the coordinate `j + 1`. -/
noncomputable def curvePolarRows (p : MvPolynomial (Fin (k + 2)) ℝ) (M₀ : ℝ) (d' : ℕ) :
    Fin (k + 1) → MvPolynomial (Fin (k + 1)) (Polynomial (InfinitesimalField ℝ)) :=
  parameterizedPolarRows (MvPolynomial.map (infinitesimalFieldConstant ℝ) (p ^ 2))
    (infinitesimalFieldConstant ℝ 1) (infinitesimalFieldConstant ℝ 1) (infinitesimalFieldConstant
      ℝ M₀)
    (normalizedSamplingParameter ℝ) d'

/-- The deformed equation of the fiber over the real value `s`. -/
noncomputable def deformedFiber (p : MvPolynomial (Fin (k + 2)) ℝ) (M₀ : ℝ) (d' : ℕ) (s : ℝ) :
    MvPolynomial (Fin (k + 1)) (InfinitesimalField ℝ) :=
  MvPolynomial.map (Polynomial.eval₂RingHom (infinitesimalFieldConstant ℝ)
    (normalizedSamplingParameter ℝ))
    (polarPencil (fiberPolynomial p s ^ 2) 1 1 M₀ d')

/-- The deformed equation followed by its derivatives in the coordinates other than the first. -/
noncomputable def deformedRows (p : MvPolynomial (Fin (k + 2)) ℝ) (M₀ : ℝ) (d' : ℕ) (s : ℝ) :
    Fin (k + 1) → MvPolynomial (Fin (k + 1)) (InfinitesimalField ℝ) :=
  Fin.cons (deformedFiber p M₀ d' s) (fun i : Fin k => pderiv i.succ (deformedFiber p M₀ d' s))

/-- The deformed equation is `η⁻¹` times the sampling deformation of `p(s, ·)²`. -/
theorem deformedFiber_eq (p : MvPolynomial (Fin (k + 2)) ℝ) (M₀ : ℝ) (d' : ℕ) (s : ℝ) :
    deformedFiber p M₀ d' s = C (boundedInfinitesimalParameter ℝ).val⁻¹ *
      infinitesimalSamplingDeformation (fiberPolynomial p s ^ 2) (diagonalEnclosingHeight k d' 1 1
        M₀) :=
  map_polarPencil_normalizedParameter _ _ _ _ _

/-- **Polar rows, specialized.** Specializing the first coordinate to `ι s` turns the polar rows into the deformed
fiber equation and its derivatives in the coordinates other than the first. -/
theorem eval_curvePolarRows (p : MvPolynomial (Fin (k + 2)) ℝ) (M₀ : ℝ) (d' : ℕ) (s : ℝ)
    (z : Fin (k + 1) → InfinitesimalField ℝ) (j : Fin (k + 1)) :
    eval₂Hom (Polynomial.evalRingHom (infinitesimalFieldConstant ℝ s)) z (curvePolarRows p M₀ d'
      j) =
      eval z (deformedRows p M₀ d' s j) := by
  let ι := infinitesimalFieldConstant ℝ
  let c := normalizedSamplingParameter ℝ
  have h1 := map_parameterizedPolarRows_eq (RingHom.id _) (ι s) (MvPolynomial.map ι (p ^ 2))
    (ι 1) (ι 1) (ι M₀) c d' j
  have h2 := map_firstParameter_specialize ι s (p ^ 2)
  have h3 := map_polarPencilRows_base_change ι c (fiberPolynomial p s ^ 2) 1 1 M₀ d' j
  have hP : MvPolynomial.map (Polynomial.evalRingHom s) (firstCoordinateAsParameter (p ^ 2)) =
      fiberPolynomial p s ^ 2 := by
    rw [fiberPolynomial, map_pow, map_pow]
  rw [hP] at h2
  simp only [RingHom.id_apply] at h1
  rw [coe_eval₂Hom, ← eval_map]
  change eval z (MvPolynomial.map (Polynomial.eval₂RingHom (RingHom.id _) (ι s))
    (curvePolarRows p M₀ d' j)) = _
  rw [curvePolarRows, h1]
  change eval z (MvPolynomial.map (Polynomial.evalRingHom c) (polarPencilRows
    (MvPolynomial.map (Polynomial.evalRingHom (ι s)) (firstCoordinateAsParameter (MvPolynomial.map
      ι (p ^ 2))))
    (ι 1) (ι 1) (ι M₀) d' j)) = _
  rw [h2, ← h3]
  refine Fin.cases ?_ (fun i => ?_) j
  · rfl
  · change eval z (MvPolynomial.map _ (pderiv i.succ _)) = eval z (pderiv i.succ (deformedFiber p
    M₀ d' s))
    rw [← pderiv_map]
    rfl

/-- **Standard parts at a real parameter.** The standard parts of bounded polar points of the curve system at a real
value `s` satisfy nonzero real coordinate equations, one for each free coordinate. -/
theorem exists_curve_polar_equations (p : MvPolynomial (Fin (k + 2)) ℝ) (M₀ : ℝ) :
    let d' := 2 * p.totalDegree + 4
    let N := ∏ j : Fin (k + 1), polarExponents k d' j
    ∃ E : Fin (k + 1) → Polynomial (Polynomial ℝ), ∀ i, E i ≠ 0 ∧ (E i).natDegree ≤ N ∧
      (Polynomial.Bivariate.swap (E i)).natDegree ≤
        N * ((p ^ 2).totalDegree * (1 + ∑ j : Fin (k + 1), (polarExponents k d' j - 1))) ∧
      ∀ (s : ℝ) (z : Fin (k + 1) → boundedInfinitesimalSubring ℝ),
        (∀ j, eval₂Hom (Polynomial.evalRingHom (infinitesimalFieldConstant ℝ s)) (fun j => (z
          j).val)
          (curvePolarRows p M₀ d' j) = 0) →
        (E i).evalEval s (infinitesimalStandardPart hasQuadraticFactors_real (z i)) = 0 := by
  intro d' N
  let ι := infinitesimalFieldConstant ℝ
  have ha : ι 1 ≠ 0 := by simp [ι]
  have hd : 2 < d' := by omega
  have hq : (p ^ 2).totalDegree < d' := (totalDegree_pow p 2).trans_lt (by omega)
  have h := fun i => exists_real_polar_equation (p ^ 2) ha (ι 1) (ι M₀)
    (normalizedSamplingParameter ℝ)
    hd hq i
  choose E hE0 hdeg hswap hroot using h
  refine ⟨E, fun i => ⟨hE0 i, hdeg i, hswap i, fun s z hz => hroot i s z ?_⟩⟩
  exact Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact RingHom.mem_ker.mpr (hz j))

end RealAlgebraicSets.RoadmapProof
