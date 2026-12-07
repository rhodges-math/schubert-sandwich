import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.ProjectedChart.FromBankRouting
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.ProjectedChart.PortResources

/-! # Run the chart port directly on a strided projection bank -/

namespace RelativizedClasses

open PolynomialSystems Complexity

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))

/-- The packed chart port reads directly from the preceding schedule's strided outputs. -/
abbrev projectedChartFromBank (source : LayerSchedule)
    (q coords count base m width slotStride coeffStride : ℕ) : LayerSchedule :=
  source.routeInto (projectedChartPort q coords count base m width)
    (projectedChartFromBankRoute q count slotStride coeffStride)

private theorem projectedChartFromBank_contents_eq {q b coords base m width : ℕ} (hb : 1 < base)
    (source : LayerSchedule) (input : Fin source.literalCount → Bool)
    (p : Fin coords → Polynomial (MvPolynomial (Fin b) ℤ))
    (hp : ∀ slot, (flattenUnivariate b (p slot)).totalDegree < base) (slotStride coeffStride : ℕ)
    (hRead : ∀ (slot : Fin coords) (e : Fin (b + 1) →₀ ℕ), (∀ i, e i < base) →
      ∀ bit : Fin (2 ^ q),
        source.contents input source.depth
          (slot.val * slotStride + radixExponent base e * coeffStride + bit.val) =
        modularBit ((flattenUnivariate b (p slot)).coeff e : Word q) bit) :
    let count := base ^ (b + 1)
    let T := projectedChartPort q coords count base m width
    let C := projectedChartFromBank source q coords count base m width slotStride coeffStride
    C.contents input C.depth =
      T.contents
        (projectedChartPortInputs (fun slot => radixWordPolynomial (q := q) base
          (flattenUnivariate b (p slot)))) T.depth := by
  intro count T C
  have hEntry := projectedChartFromBank_inputs hb p hp slotStride coeffStride
    (source.contents input source.depth) hRead
  have hRoute := source.routeInto_contents T
    (projectedChartFromBankRoute q count slotStride coeffStride) input
  change C.contents input C.depth = T.contents (fun wire : Fin (coords * projectedChartPrefix q) =>
    (projectedChartFromBankRoute q count slotStride coeffStride wire.val).eval
      (source.contents input source.depth)) T.depth at hRoute
  rw [hEntry] at hRoute
  exact hRoute

/-- The composed stage returns each scaled chart prefix for an arbitrary projected family. -/
theorem projectedChartFromBank_contents_inputs {q b coords base m width coefficientWidth : ℕ}
    (hb : 1 < base) (source : LayerSchedule) (input : Fin source.literalCount → Bool)
    (p : Fin coords → Polynomial (MvPolynomial (Fin b) ℤ))
    (hp : ∀ i, (flattenUnivariate b (p i)).totalDegree < base)
    (slotStride coeffStride : ℕ)
    (hRead : ∀ (slot : Fin coords) (e : Fin (b + 1) →₀ ℕ), (∀ i, e i < base) →
      ∀ bit : Fin (2 ^ q),
        source.contents input source.depth
          (slot.val * slotStride + radixExponent base e * coeffStride + bit.val) =
        modularBit ((flattenUnivariate b (p slot)).coeff e : Word q) bit)
    (hCount : base ^ (b + 1) ≤ 2 ^ q)
    (hCoeff : ∀ i d,
      ((radixPolynomial base (flattenUnivariate b (p i))).coeff d).natAbs ≤ 2 ^ coefficientWidth)
    (hOrder : m + 1 < 2 ^ q)
    (hWidth : hasseOperandBound base (m + 1) coefficientWidth ≤ width)
    (hCapacity : fixedScaleDivisionCapacity (width + 1) width < 2 ^ q)
    (slot : Fin coords) (d bit : Fin (2 ^ q)) :
    let C :=
      projectedChartFromBank source q coords (base ^ (b + 1)) base m width slotStride coeffStride
    C.contents input C.depth (projectedChartPortAddress slot d bit).val =
      polynomialPrefixBits (radixWordPolynomial (q := q) base
        (flattenUnivariate b
          (Polynomial.C (projectedChartScale m slot.val : MvPolynomial (Fin b) ℤ) *
            Polynomial.hasseDeriv (projectedChartOrder m slot.val) (p slot))))
        (polynomialPrefixAddress d bit) := by
  intro C
  have h := projectedChartFromBank_contents_eq (m := m) (width := width) hb source input p hp
    slotStride coeffStride hRead
  let T := projectedChartPort q coords (base ^ (b + 1)) base m width
  let entry := projectedChartPortInputs
    (fun j => radixWordPolynomial (q := q) base (flattenUnivariate b (p j)))
  let address := projectedChartPortAddress slot d bit
  refine (congrFun h address.val).trans ((T.eval_eq_contents entry address).symm.trans ?_)
  exact projectedChartPort_eval_inputs hb p hp hCount hCoeff hOrder hWidth hCapacity slot d bit

/-- A strided bank of the defining projections yields the denominator-first projected chart. -/
theorem projectedChartFromBank_contents {q b n base m width coefficientWidth : ℕ}
    (hb : 1 < base) (source : LayerSchedule) (input : Fin source.literalCount → Bool)
    (R : MvPolynomial (Option (Fin n)) (MvPolynomial (Fin b) ℤ)) (direction : ℕ)
    (hp : ∀ i, (flattenUnivariate b (projectedChartSource R direction i)).totalDegree < base)
    (slotStride coeffStride : ℕ)
    (hRead : ∀ (i : Option (Fin n)) (e : Fin (b + 1) →₀ ℕ), (∀ j, e j < base) →
      ∀ bit : Fin (2 ^ q),
        source.contents input source.depth
          ((liftCoordinateEquiv n i).val * slotStride + radixExponent base e * coeffStride +
            bit.val) =
        modularBit
          ((flattenUnivariate b (projectedChartSource R direction i)).coeff e : Word q) bit)
    (hCount : base ^ (b + 1) ≤ 2 ^ q)
    (hCoeff : ∀ i d,
      ((radixPolynomial base
        (flattenUnivariate b (projectedChartSource R direction i))).coeff d).natAbs ≤
          2 ^ coefficientWidth)
    (hOrder : m + 1 < 2 ^ q)
    (hWidth : hasseOperandBound base (m + 1) coefficientWidth ≤ width)
    (hCapacity : fixedScaleDivisionCapacity (width + 1) width < 2 ^ q)
    (i : Option (Fin n)) (d bit : Fin (2 ^ q)) :
    let C :=
      projectedChartFromBank source q (n + 1) (base ^ (b + 1)) base m width slotStride coeffStride
    C.contents input C.depth (projectedChartPortAddress (liftCoordinateEquiv n i) d bit).val =
      polynomialPrefixBits (radixWordPolynomial (q := q) base
        (flattenUnivariate b (projectedChart R direction m i)))
      (polynomialPrefixAddress d bit) := by
  let p := fun slot => projectedChartSource R direction ((liftCoordinateEquiv n).symm slot)
  have hBank (slot : Fin (n + 1)) (e : Fin (b + 1) →₀ ℕ) (he : ∀ j, e j < base)
      (j : Fin (2 ^ q)) :
      source.contents input source.depth
          (slot.val * slotStride + radixExponent base e * coeffStride + j.val) =
        modularBit ((flattenUnivariate b (p slot)).coeff e : Word q) j := by
    simpa only [Equiv.apply_symm_apply, p] using hRead ((liftCoordinateEquiv n).symm slot) e he j
  have h := projectedChartFromBank_contents_inputs hb source input p
    (fun slot => hp ((liftCoordinateEquiv n).symm slot)) slotStride coeffStride hBank hCount
    (fun slot => hCoeff ((liftCoordinateEquiv n).symm slot))
    hOrder hWidth hCapacity (liftCoordinateEquiv n i) d bit
  dsimp only [p] at h
  rw [Equiv.symm_apply_apply, ← projectedChart_eq_portValue] at h
  exact h

end RelativizedClasses
