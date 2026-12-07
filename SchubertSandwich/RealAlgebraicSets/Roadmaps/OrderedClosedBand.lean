import SchubertSandwich.RealAlgebraicSets.Roadmaps.ClosedBandFormula
import SchubertSandwich.RealAlgebraicSets.Roadmaps.RealClosedBandComponents

/-! # Regular closed bands over ordered real closed extensions -/

namespace RealAlgebraicSets

open Set MvPolynomial PolynomialSystems OrderedPolynomialFormula

variable {m n E I : ℕ}

private theorem realClosedBand_componentCompatibility
    (p : Fin E → MvPolynomial (Fin (m + n)) ℤ) (q : Fin I → MvPolynomial (Fin (m + n)) ℤ)
    (g : MvPolynomial (Fin (m + n)) ℤ) (a b h : MvPolynomial (Fin m) ℤ) (c : Fin m → ℝ)
    (hmark : (closedBandMarkedHeight a b h).holds c)
    (hbound : (basicPolynomialFormula p q).boxBounded.holds c)
    (hreg : (polynomialClosedBandRegularity p q g a b).holds c) :
    (componentCompatibilityFormula
      (uniformDefinableConnectedCover.{0} (polynomialClosedBandFormula p q g a b))
      (uniformDefinableConnectedCover.{0} (polynomialLevelFormula p q g h))).holds c := by
  let P (i : Fin E) (x : Fin n → ℝ) := eval x (specializeCoefficientBlock c (p i))
  let Q (j : Fin I) (x : Fin n → ℝ) := eval x (specializeCoefficientBlock c (q j))
  let G (x : Fin n → ℝ) := eval x (specializeCoefficientBlock c g)
  let a' := eval₂Hom (Int.castRingHom ℝ) c a
  let b' := eval₂Hom (Int.castRingHom ℝ) c b
  let h' := eval₂Hom (Int.castRingHom ℝ) c h
  have hS (x : Fin n → ℝ) : x ∈ basicClosedSet P Q ↔
      (basicPolynomialFormula p q).holds (prependVector c n x) := by
    rw [holds_basicPolynomialFormula]
    simp only [basicClosedSet, Set.mem_ofPred_eq, P, Q, eval_specializeCoefficientBlock]
  have hGval (x : Fin n → ℝ) : G x = eval₂Hom (Int.castRingHom ℝ) (prependVector c n x) g :=
    eval_specializeCoefficientBlock c x g
  have hU : {x : Fin n → ℝ | (polynomialClosedBandFormula p q g a b).holds (prependVector c n x)} =
      basicClosedSet P Q ∩ G ⁻¹' Icc a' b' := by
    ext x
    rw [Set.mem_ofPred_eq, holds_polynomialClosedBandFormula, Set.mem_inter_iff, hS, mem_preimage,
      hGval]
  have hL : {x : Fin n → ℝ | (polynomialLevelFormula p q g h).holds (prependVector c n x)} =
      basicClosedSet P Q ∩ G ⁻¹' {h'} := by
    ext x
    rw [Set.mem_ofPred_eq, holds_polynomialLevelFormula, Set.mem_inter_iff, hS, mem_preimage,
      mem_singleton_iff, hGval]
  have hP (i : Fin E) : ContDiff ℝ 2 (P i) := contDiff_eval_mvPolynomial _
  have hQ (i : Fin I) : ContDiff ℝ 2 (Q i) := contDiff_eval_mvPolynomial _
  have hG : ContDiff ℝ 2 G := contDiff_eval_mvPolynomial _
  obtain ⟨R, _, hR⟩ := (holds_boxBounded _ c).mp hbound
  have hbox : basicClosedSet P Q ⊆ Icc (fun _ => -R) (fun _ => R) := by
    intro x hx
    exact ⟨fun i => (abs_lt.mp (hR x ((hS x).mp hx) i)).1.le,
      fun i => (abs_lt.mp (hR x ((hS x).mp hx) i)).2.le⟩
  have hcompact := isCompact_Icc.of_isClosed_subset (isClosed_basicClosedSet
    (fun i => (hP i).continuous) (fun i => (hQ i).continuous)) hbox
  have hregular (x : Fin n → ℝ) (hx : x ∈ basicClosedSet P Q ∩ G ⁻¹' Icc a' b') :
      RegularActiveLevel P Q G x := by
    apply (regularActiveLevel_iff_polynomialFormula p q g c x).mpr
    exact (holds_polynomialClosedBandRegularity p q g a b c).mp hreg x
      (show x ∈ {y : Fin n → ℝ | (polynomialClosedBandFormula p q g a b).holds
        (prependVector c n y)}
        from hU.symm ▸ hx)
  exact real_closedBand_componentCompatibility _ _ c ((holds_closedBandMarkedHeight a b h
    c).mp hmark)
    hP hQ hG hcompact hregular hU hL

/-- In an ordered real closed extension, every component of a closed
regular polynomial band clips to a component at each marked level. -/
theorem polynomialClosedBand_compatibility
    {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K]
    (hK : HasQuadraticFactors K) (f : ℝ →+* K) (hf : StrictMono f)
    (p : Fin E → MvPolynomial (Fin (m + n)) ℤ) (q : Fin I → MvPolynomial (Fin (m + n)) ℤ)
    (g : MvPolynomial (Fin (m + n)) ℤ) (a b h : MvPolynomial (Fin m) ℤ) (c : Fin m → K)
    (hmark : (closedBandMarkedHeight a b h).holds c)
    (hbound : (basicPolynomialFormula p q).boxBounded.holds c)
    (hreg : (polynomialClosedBandRegularity p q g a b).holds c) :
    (componentCompatibilityFormula
      (uniformDefinableConnectedCover.{0} (polynomialClosedBandFormula p q g a b))
      (uniformDefinableConnectedCover.{0} (polynomialLevelFormula p q g h))).holds c := by
  let : IsRealClosed ℝ := isRealClosed_real
  let band := uniformDefinableConnectedCover.{0} (polynomialClosedBandFormula p q g a b)
  let slice := uniformDefinableConnectedCover.{0} (polynomialLevelFormula p q g h)
  let prem := (closedBandMarkedHeight a b h).conj
    ((basicPolynomialFormula p q).boxBounded.conj (polynomialClosedBandRegularity p q g a b))
  let result := componentCompatibilityFormula band slice
  let stmt := prem.neg.disj result
  have hR (x : Fin m → ℝ) : stmt.holds x := by
    change ¬prem.holds x ∨ result.holds x
    by_cases h : prem.holds x
    · exact Or.inr (realClosedBand_componentCompatibility p q g a b _ x h.1 h.2.1 h.2.2)
    · exact Or.inl h
  have hh := stmt.forall_holds_along_embedding hasQuadraticFactors_real hK f hf hR c
  exact (show ¬prem.holds c ∨ result.holds c from hh).resolve_left (fun hn => hn ⟨hmark,
    hbound, hreg⟩)

end RealAlgebraicSets
