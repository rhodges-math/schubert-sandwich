import SchubertSandwich.AlgebraicAlgorithms.Neff.Split.Factor.Interface
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Rational.MomentError
import SchubertSandwich.AlgebraicAlgorithms.Neff.Arithmetic.Roots.CertifiedFactor

/-! # Factors layer: the selected contour avoids the node's roots

At a valid node with a selected split, the three sides of the rational splitting triangle used by
`evaluateMoment` miss every root, the band is below `2d+1`, and the recovery only reads the
moments `0, …, degree`. -/

namespace RelativizedClasses

open Complex Polynomial PolynomialSystems
open scoped Polynomial ComplexConjugate

/-- The rational recovery reads only the moments of index at most its degree. -/
theorem factor_rationalNeffFactor_congr {degree : ℕ} {m m' : ℕ → GaussianRational}
    (h : ∀ j ≤ degree, m j = m' j) :
    rationalNeffFactor degree m = rationalNeffFactor degree m' := by
  have hM : newtonCoefficientMatrix m degree = newtonCoefficientMatrix m' degree := by
    funext i j
    by_cases hij : j < i
    · have hi := i.isLt
      rw [newtonCoefficientMatrix_below _ hij, newtonCoefficientMatrix_below _ hij, h _ (by omega)]
    · rw [newtonCoefficientMatrix_above _ (not_lt.mp hij), newtonCoefficientMatrix_above _
      (not_lt.mp hij)]
  simp only [rationalNeffFactor, hM]

/-- A selected split of a valid node has its band below `2d+1` and its contour avoids all roots. -/
theorem factor_select_avoid {b : NeffRecursionBudget} {radius separation : ℝ}
    (hguard : b.Guard radius separation) {P : ℚ[X]} (hP : b.Valid radius separation P)
    (hdeg : 2 ≤ P.natDegree) {s : RationalNeffSplit}
    (hsel : (b.atDegree P.natDegree).select P = some s) (side : Bool) :
    s.band < 2 * P.natDegree + 1 ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((P.map (algebraMap ℚ GaussianRational)).map GaussianRational.toComplex).eval
          (contourPoint (neffSplitTriangle side ((s.center : ℚ) : ℝ)
            (neffGeometricRadius (b.atDegree P.natDegree).denominator (b.atDegree
              P.natDegree).startBits
              (b.atDegree P.natDegree).samples) ((s.slope P.natDegree : ℚ) : ℝ)).first
            (neffSplitTriangle side ((s.center : ℚ) : ℝ)
            (neffGeometricRadius (b.atDegree P.natDegree).denominator (b.atDegree
              P.natDegree).startBits
              (b.atDegree P.natDegree).samples) ((s.slope P.natDegree : ℚ) : ℝ)).second t) ≠ 0 ∧
      ((P.map (algebraMap ℚ GaussianRational)).map GaussianRational.toComplex).eval
          (contourPoint (neffSplitTriangle side ((s.center : ℚ) : ℝ)
            (neffGeometricRadius (b.atDegree P.natDegree).denominator (b.atDegree
              P.natDegree).startBits
              (b.atDegree P.natDegree).samples) ((s.slope P.natDegree : ℚ) : ℝ)).second
            (neffSplitTriangle side ((s.center : ℚ) : ℝ)
            (neffGeometricRadius (b.atDegree P.natDegree).denominator (b.atDegree
              P.natDegree).startBits
              (b.atDegree P.natDegree).samples) ((s.slope P.natDegree : ℚ) : ℝ)).third t) ≠ 0 ∧
      ((P.map (algebraMap ℚ GaussianRational)).map GaussianRational.toComplex).eval
          (contourPoint (neffSplitTriangle side ((s.center : ℚ) : ℝ)
            (neffGeometricRadius (b.atDegree P.natDegree).denominator (b.atDegree
              P.natDegree).startBits
              (b.atDegree P.natDegree).samples) ((s.slope P.natDegree : ℚ) : ℝ)).first
            (neffSplitTriangle side ((s.center : ℚ) : ℝ)
            (neffGeometricRadius (b.atDegree P.natDegree).denominator (b.atDegree
              P.natDegree).startBits
              (b.atDegree P.natDegree).samples) ((s.slope P.natDegree : ℚ) : ℝ)).third t) ≠ 0 := by
  let B := b.atDegree P.natDegree
  let pR := P.map (Rat.castHom ℝ)
  let Pc := pR.map Complex.ofRealHom
  let roots := complexRootEnumeration Pc
  obtain ⟨reflect, s', _, hselect, hband, hgeom⟩ := b.valid_select hguard hP hdeg
  have hss : s' = s := Option.some.inj (hselect.symm.trans hsel)
  rw [hss] at hband hgeom
  have hpC : Pc.Monic := (hP.monic.map (Rat.castHom ℝ)).map Complex.ofRealHom
  have hPdegree : Pc.natDegree = P.natDegree :=
    (natDegree_map_eq_of_injective (f := Complex.ofRealHom) Complex.ofReal_injective pR).trans
      (natDegree_map_eq_of_injective (Rat.castHom ℝ).injective P)
  have hc : B.degree = Fintype.card (Fin Pc.natDegree) := by rw [Fintype.card_fin, hPdegree]; rfl
  have hn : 0 < B.degree := by change 0 < P.natDegree; omega
  have hfac := complexRootEnumeration_factor hpC
  have hroot (i : Fin Pc.natDegree) : Pc.IsRoot (roots i) :=
    complexRootEnumeration_isRoot hpC.ne_zero i
  have hb (i : Fin Pc.natDegree) : ‖roots i‖ ≤ b.nodeRadius radius P.natDegree :=
    hP.bounded _ (hroot i)
  obtain ⟨_, hroom, _, _⟩ := hguard.atDegree P.natDegree
  have hclear : 0 < (B.clearance : ℝ) := by rw [NeffPanelBudget.clearance_cast]; positivity
  have hcap (i : Fin Pc.natDegree) : ‖roots i‖ ≤ (B.cap : ℝ) :=
    (hb i).trans (by linarith [hroom, hclear])
  have hcapPos : (0 : ℝ) < B.cap := by rw [NeffPanelBudget.cap_cast]; positivity
  obtain ⟨hR4, _, _⟩ := B.radius_bounds hn (B.cap_cast.le)
  obtain ⟨h₀, h₁, h₂, h₃, _, hsmall⟩ := B.slope_spec hn s hband
  have hden : 0 < B.denominator := by unfold NeffPanelBudget.denominator; positivity
  have hγ : 0 < (s.slope B.degree : ℝ) := by
    have hd : (0 : ℝ) < B.denominator := by exact_mod_cast hden
    exact (show 0 < 8 / (B.denominator : ℝ) by positivity).trans_le hsmall
  have hmid : (s.slope B.degree : ℝ) = ((s.low B.degree : ℝ) + (s.high B.degree : ℝ)) / 2 := by
    unfold RationalNeffSplit.slope
    push_cast
    rfl
  have hv : ∀ i, |(roots i).im| < (s.low B.degree : ℝ) * |(roots i).re - (s.center : ℝ)| ∨
      (s.high B.degree : ℝ) * |(roots i).re - (s.center : ℝ)| < |(roots i).im| := by
    rw [hc]
    exact hgeom.vacant
  have hx : |((s.center : ℚ) : ℝ)| ≤ (B.cap : ℝ) := hgeom.center_limit.le
  have hrad : 2 * (B.cap : ℝ) < neffGeometricRadius B.denominator B.startBits B.samples := by
    linarith
  have hrootCap (i : Fin Pc.natDegree) : |(roots i).re| ≤ (B.cap : ℝ) :=
    (Complex.abs_re_le_norm _).trans (hcap i)
  have hRay (i : Fin Pc.natDegree) :
      |(roots i).im| ≠ (s.slope B.degree : ℝ) * |(roots i).re - (s.center : ℝ)| := by
    have hl : (s.low B.degree : ℝ) ≤ (s.slope B.degree : ℝ) := by linarith
    have hh : (s.slope B.degree : ℝ) ≤ (s.high B.degree : ℝ) := by linarith
    exact (hv i).elim
      (fun h => (h.trans_le (mul_le_mul_of_nonneg_right hl (abs_nonneg _))).ne)
      (fun h => ((mul_le_mul_of_nonneg_right hh (abs_nonneg _)).trans_lt h).ne')
  have havoid (i : Fin Pc.natDegree) :
      (neffSplitTriangle side ((s.center : ℚ) : ℝ)
        (neffGeometricRadius B.denominator B.startBits B.samples) ((s.slope B.degree : ℚ)
          : ℝ)).Avoids
        (roots i) :=
    neffSplitTriangle_avoids side hx hrad hγ.le (hrootCap i) (hRay i)
  have hpoly : (P.map (algebraMap ℚ GaussianRational)).map GaussianRational.toComplex = Pc :=
    gaussianPolynomial_realCast P
  have havoid' (z : ℂ) (hz : ∀ i, z ≠ roots i) :
      ((P.map (algebraMap ℚ GaussianRational)).map GaussianRational.toComplex).eval z ≠ 0 := by
    rw [hpoly, hfac, eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    simpa only [eval_sub, eval_X, eval_C, sub_ne_zero] using hz i
  refine ⟨hband, fun t ht => ⟨havoid' _ (fun i => (havoid i).1 t ht),
    havoid' _ (fun i => (havoid i).2.1 t ht), havoid' _ (fun i => ?_)⟩⟩
  have h := (havoid i).2.2 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have he : ∀ T : ContourTriangle, contourPoint T.third T.first (1 - t) = contourPoint T.first
    T.third t := by
    intro T
    simp only [contourPoint, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [he] at h
  exact h

end RelativizedClasses
