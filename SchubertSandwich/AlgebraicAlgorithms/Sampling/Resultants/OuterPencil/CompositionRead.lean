import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.OuterPencil.ComposeLayout
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.OuterPencil.EquationRead
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Construction.OuterResultantInputs
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.ExponentSplit
import SchubertSandwich.AlgebraicAlgorithms.Algebra.Flat.AffineResultant

/-! # Exact words of the nested outer resultant -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))
private abbrev BasePolynomial (b : ℕ) := MvPolynomial (Fin b) ℤ

variable {n b : ℕ}

/-- The bounds used in passing from equation words to the exact determinant. -/
structure OuterPencilResultantBounds (base degree sampleBits : ℕ)
    (p : MvPolynomial (Fin n) (Polynomial (BasePolynomial b))) : Prop where
  equation : ∀ (i : Fin n) (s : Fin (base ^ n)),
    ((flatGradientEquations p (negativePurePowers degree) i).coeff
      (exponentAtAddress base s.val)).totalDegree < base
  entry : ∀ i j, (paddedAffineResultantMatrix base
    (flatGradientEquations p (negativePurePowers degree)) (degree - 1)
    (flatGradientLinearForm n b) i j).totalDegree < base
  resultant : (flattenResultant n b
    (symbolicResultant (gradientPencil p (negativePurePowers degree)) (degree - 1))).totalDegree
      < base
  sample : ∀ i : Fin (base ^ (n + 1 + (b + 2))),
    |(radixMatrixSample base (paddedAffineResultantMatrix base
      (flatGradientEquations p (negativePurePowers degree)) (degree - 1)
      (flatGradientLinearForm n b)) (i.val : ℤ)).det| ≤ 2 ^ sampleBits

/-- The flat gradient coefficient bank agrees with the standard resultant indexing. -/
theorem outerPencilResultantInput_coeff {q base degree : ℕ} (hBase : 1 < base)
    (hCount : base ^ (n + 1 + (b + 2)) ≤ 2 ^ q)
    (p : MvPolynomial (Fin n) (Polynomial (BasePolynomial b)))
    (hFlat : (flattenStationarity n b p).totalDegree < base) (hp : p.totalDegree < base)
    (hDegree : degree < base) (S : LayerSchedule) (input : Fin S.literalCount → Bool)
    (hRead : ∀ a bit : Fin (2 ^ q), S.contents input S.depth (a.val * 2 ^ q + bit.val) =
      modularBit ((radixWordPolynomial (q := q) base (flattenStationarity n b p)).coeff a.val) bit)
    (i : Fin n) (s : Fin (base ^ n)) (e : Fin (n + 1 + (b + 2)) →₀ ℕ)
    (he : ∀ j, e j < base) (bit : Fin (2 ^ q)) :
    let C := outerPencilFromStationary S q n base degree
    C.contents input C.depth
      (((i.val * base ^ n + s.val) * 2 ^ q + radixExponent base e) *
        (productSchedule q).width + bit.val) =
      modularBit (((flatGradientEquations p (negativePurePowers degree) i).coeff
        (exponentAtAddress base s.val)).coeff e : Word q) bit := by
  obtain ⟨t, outer, inner, u, rfl⟩ := exists_resultantFlatExponent (n := n) (b := b) e
  have ⟨ht, ho, hi, hu⟩ := (resultantFlatExponent_digits_iff (outer := outer) (inner :=
    inner) t u).mp he
  have hs := exponentAtAddress_lt (n := n) (Nat.zero_lt_of_lt hBase) s.val
  have h := outerPencilFromStationary_coeff hBase hCount p hFlat hp hDegree S input hRead i
    (exponentAtAddress base s.val) t u hs ht ho hi hu bit
  simpa only [outerPencilEquationPosition, radixExponent_exponentAtAddress hBase s] using h

/-- The computed outer resultant has the exact coefficients of the symbolic nested pencil. -/
theorem outerPencilResultantSchedule_coeff {q base degree sampleBits : ℕ} (hq : 0 < q)
    (hBase : 1 < base) (hOrder : base ^ n + 1 ≤ 2 ^ q)
    (hTruncation : affineResultantDegree n (degree - 1) < base)
    (hCount : base ^ (n + 1 + (b + 2)) + 1 ≤ 2 ^ q)
    (p : MvPolynomial (Fin n) (Polynomial (BasePolynomial b)))
    (hFlat : (flattenStationarity n b p).totalDegree < base) (hp : p.totalDegree < base)
    (hDegree : degree < base) (hFit : OuterPencilResultantBounds base degree sampleBits p)
    (S : LayerSchedule) (input : Fin S.literalCount → Bool)
    (hRead : ∀ a bit : Fin (2 ^ q), S.contents input S.depth (a.val * 2 ^ q + bit.val) =
      modularBit ((radixWordPolynomial (q := q) base (flattenStationarity n b p)).coeff a.val) bit)
    (e : Fin (n + 1 + (b + 2)) →₀ ℕ) (he : ∀ j, e j < base) (bit : Fin (2 ^ q)) :
    let count := base ^ (n + 1 + (b + 2))
    let width := integerGridDeterminantWidth count sampleBits
    let C := outerPencilResultantSchedule S q n b base degree sampleBits
    fixedScaleDivisionCapacity (width + 1) width < 2 ^ q →
    C.contents input C.depth
      (radixExponent base e * (parallelDivisionSchedule q width).width + bit.val) =
      modularBit ((flattenResultant n b
        (symbolicResultant (gradientPencil p (negativePurePowers degree)) (degree - 1))).coeff e :
          Word q) bit := by
  intro count width C hWidth
  let f := flatGradientEquations p (negativePurePowers degree)
  let u := flatGradientLinearForm n b
  let G := outerPencilFromStationary S q n base degree
  have hu (j : Option (Fin n)) : u j = X (resultantVariableOrder n b (.inl j)) :=
    flattenResultant_X j
  have hEq := flatGradientResultant_eq p (negativePurePowers degree) (degree - 1)
  have hDet : (affineResultant f (degree - 1) u).totalDegree < base := by
    change (affineResultant (flatGradientEquations p (negativePurePowers degree)) (degree - 1)
      (flatGradientLinearForm n b)).totalDegree < base
    rw [hEq]
    exact hFit.resultant
  rw [← hEq]
  exact outerResultantSchedule_coeff (source := G) (sampleBits := sampleBits) input hq hBase
    (degree - 1)
    hOrder hTruncation hCount f u hu
    hFit.equation
    (outerPencilResultantInput_coeff hBase ((Nat.le_succ _).trans hCount) p hFlat hp hDegree
      S input hRead)
    hFit.entry hDet e he bit hFit.sample hWidth

end RelativizedClasses
