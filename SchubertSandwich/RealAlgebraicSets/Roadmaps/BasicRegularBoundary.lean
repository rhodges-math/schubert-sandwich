import SchubertSandwich.RealAlgebraicSets.Roadmaps.BasicCentralTrace
import SchubertSandwich.RealAlgebraicSets.Roadmaps.OrderedRegularBoundary

/-! # A basic polynomial boundary with arbitrary field coefficients -/

namespace RealAlgebraicSets

open Set MvPolynomial PolynomialSystems OrderedPolynomialFormula

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [IsRealClosed K] {n E I : ℕ}

/-- A regular boundary point approaches the strict part of its closed
component, and every nearby strict point belongs to one strict component. -/
theorem basicRegularBoundary_approach_near (hK : HasQuadraticFactors K)
    (f : ℝ →+* K) (hf : StrictMono f)
    (P : Fin E → MvPolynomial (Fin n) K) (Q : Fin I → MvPolynomial (Fin n) K)
    (G : MvPolynomial (Fin n) K) (x : Fin n → K)
    (hx : x ∈ basicPolynomialPoints P Q) (hreg : BasicRegularPoint P Q G x) :
    let S := basicPolynomialPoints P Q
    let g := fun y => eval y G
    let lower := S ∩ g ⁻¹' Iio (g x)
    x ∈ boxClosure lower ∧
    (∀ C : Set (Fin n → K), IsDefinableComponent (S ∩ g ⁻¹' Iic (g x)) C →
      x ∈ C → x ∈ boxClosure (C ∩ lower)) ∧
    ∃ D : PolynomiallyDefinableSet K n,
      IsDefinableComponent lower D.points ∧ ∃ r > 0,
        ∀ y ∈ lower, (∀ i, |y i - x i| < r) → y ∈ D.points := by
  dsimp only
  let S := basicPolynomialPoints P Q
  let height (y : Fin n → K) := eval y G
  let low := S ∩ height ⁻¹' Iio (height x)
  let up := S ∩ height ⁻¹' Iic (height x)
  let V : Fin (E + I + 1) → MvPolynomial (Fin n) K := Fin.cons G (Fin.append P Q)
  obtain ⟨m, c, W, hW⟩ := exists_integer_coefficient_block V
  let c' := prependVector c 1 (fun _ => height x)
  let g := extendCoefficientBlock (r := 1) (W 0)
  let p (i : Fin E) := extendCoefficientBlock (r := 1) (W (Fin.castAdd I i).succ)
  let q (i : Fin I) := extendCoefficientBlock (r := 1) (W (Fin.natAdd E i).succ)
  let a : MvPolynomial (Fin (m + 1)) ℤ := X (prependedIndex m 1 0)
  have hg : specializeCoefficientBlock c' g = G :=
    (specialize_extendCoefficientBlock _ _ _).trans (hW 0)
  have hp (i : Fin E) : specializeCoefficientBlock c' (p i) = P i :=
    (specialize_extendCoefficientBlock _ _ _).trans (by simpa [V] using hW (Fin.castAdd I i).succ)
  have hq (i : Fin I) : specializeCoefficientBlock c' (q i) = Q i :=
    (specialize_extendCoefficientBlock _ _ _).trans (by simpa [V] using hW (Fin.natAdd E i).succ)
  have ha : eval₂Hom (Int.castRingHom K) c' a = height x := by
    simp only [a, c', eval₂Hom_X', prependVector_prependedIndex]
  have hbasic (y : Fin n → K) :
      (basicPolynomialFormula p q).holds (prependVector c' n y) ↔ y ∈ S := by
    rw [holds_basicPolynomialFormula]
    simp only [← eval_specializeCoefficientBlock, hp, hq, S, basicPolynomialPoints, mem_ofPred_eq]
  have hheight (y : Fin n → K) : eval₂Hom (Int.castRingHom K) (prependVector c' n y) g =
    height y := by
    rw [← eval_specializeCoefficientBlock, hg]
  have hrank : (regularActivePolynomialFormula p q g).holds (prependVector c' n x) ↔
      BasicRegularPoint P Q G x := by
    rw [holds_regularActivePolynomialFormula]
    simp only [polynomialDirectionalValue, ← eval_specializeCoefficientBlock,
      specializeCoefficientBlock_pderiv,
      hp, hq, hg, BasicRegularPoint]
  let F := polynomialSublevelFormula p q g a
  let T := polynomialStrictSublevelFormula p q g a
  let A := uniformDefinableConnectedCover.{0} F
  let B := uniformDefinableConnectedCover.{0} T
  have hF (y : Fin n → K) : F.holds (prependVector c' n y) ↔ y ∈ up := by
    rw [show F = polynomialSublevelFormula p q g a from rfl, holds_polynomialSublevelFormula,
      hbasic, hheight, ha]
    rfl
  have hT (y : Fin n → K) : T.holds (prependVector c' n y) ↔ y ∈ low := by
    rw [show T = polynomialStrictSublevelFormula p q g a from rfl,
      holds_polynomialStrictSublevelFormula,
      hbasic, hheight, ha]
    rfl
  have hreg' : (polynomialRegularBoundaryFormula p q g a).holds (prependVector c' n x) := by
    rw [holds_polynomialRegularBoundaryFormula, hbasic, hheight, ha, hrank]
    exact ⟨hx, rfl, hreg⟩
  obtain ⟨happroach, hnear⟩ := polynomialRegularBoundary_conclusions hK f hf p q g a c' x hreg'
  have hApp := (holds_componentApproachFormula A T c' x).mp happroach
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨y, ⟨hylo, _⟩, hyx⟩ := hApp r hr
    exact ⟨y, (hT y).mp hylo, hyx⟩
  · intro C hC hxC r hr
    obtain ⟨y, ⟨hylo, hyA⟩, hyx⟩ := hApp r hr
    obtain ⟨D, hxD, hyD, hD⟩ := (A.holds_componentFormula hK c' x y).mp hyA
    have he : {z : Fin n → K | F.holds (prependVector c' n z)} = up := Set.ext hF
    have hDC : D.points = C := (he ▸ hD).eq_of_inter hC ⟨x, hxD, hxC⟩
    exact ⟨y, ⟨hDC ▸ hyD, (hT y).mp hylo⟩, hyx⟩
  · obtain ⟨y, hylo, r, hr, hloc⟩ := (holds_componentNeighborhoodFormula B c' x).mp hnear
    obtain ⟨D, hyD, hD⟩ := B.exists_component hK c' y hylo
    have he : {z : Fin n → K | T.holds (prependVector c' n z)} = low := Set.ext hT
    have hD' : IsDefinableComponent low D.points := he ▸ hD
    refine ⟨D, hD', r, hr, fun z hz hzx => ?_⟩
    obtain ⟨E', hyE, hzE, hE⟩ := (B.holds_componentFormula hK c' y z).mp (hloc z
      ((hT z).mpr hz) hzx)
    have hED := hE.eq_of_inter hD ⟨y, hyE, hyD⟩
    exact hED ▸ hzE

end RealAlgebraicSets
