import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.ProjectionCoordinateBankCoeff

/-! # The projected chart read directly from the raw resultant coefficients -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial Complexity

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))
private abbrev RawResultant (n b : ℕ) :=
  MvPolynomial (Option (Fin (n + 1))) (Polynomial (Polynomial (MvPolynomial (Fin b) ℤ)))

/-- The physical numerator and denominator words equal the defining chart. -/
theorem resultantChartFromBank_contents {q n b base outer inner lift m width coefficientWidth : ℕ}
    (hq : 0 < q) (hb : 1 < base) (ho : outer < base) (hi : inner < base) (hl : lift < base)
    (hN : base ^ (n + 2 + (b + 2)) ≤ 2 ^ q)
    (P : RawResultant n b) (hP : (flattenResultant (n + 1) b P).totalDegree < base)
    (hR : (dropLiftCoefficient (nestedCoefficient P outer inner) lift).totalDegree < base)
    (direction stride : ℕ)
    (hPower : ∀ t : Fin (base ^ (n + 1)), momentProjectionExponent n base t.val < 2 ^ q)
    (S : LayerSchedule) (input : Fin S.literalCount → Bool)
    (hRead : ∀ (e : Fin (n + 2 + (b + 2)) →₀ ℕ), (∀ i, e i < base) → ∀ bit : Fin (2 ^ q),
      S.contents input S.depth (radixExponent base e * stride + bit.val) =
        modularBit ((flattenResultant (n + 1) b P).coeff e : Word q) bit)
    (hChart : let R := dropLiftCoefficient (nestedCoefficient P outer inner) lift
      ∀ i, (flattenUnivariate b (projectedChartSource R direction i)).totalDegree < base)
    (hCoeff : let R := dropLiftCoefficient (nestedCoefficient P outer inner) lift
      ∀ i d, ((radixPolynomial base (flattenUnivariate b (projectedChartSource R direction
        i))).coeff d).natAbs ≤
        2 ^ coefficientWidth)
    (hOrder : m + 1 < 2 ^ q) (hWidth : hasseOperandBound base (m + 1) coefficientWidth ≤ width)
    (hCapacity : fixedScaleDivisionCapacity (width + 1) width < 2 ^ q)
    (slot : Option (Fin n)) (e bit : Fin (2 ^ q)) :
    let C := resultantChartFromBank S q n b base outer inner lift direction stride m width
    let R := dropLiftCoefficient (nestedCoefficient P outer inner) lift
    C.contents input C.depth (projectedChartPortAddress (liftCoordinateEquiv n slot) e bit).val =
      polynomialPrefixBits (radixWordPolynomial (q := q) base
        (flattenUnivariate b (projectedChart R direction m slot))) (polynomialPrefixAddress
          e bit) := by
  intro C R
  let count := base ^ (n + 2 + (b + 2))
  let B := projectionCoordinateBank S q n count base outer inner lift direction stride
  let W := projectionCoordinateWorker q n count base outer inner lift direction 0
  have hCount : base ^ (b + 1) ≤ 2 ^ q :=
    (Nat.pow_le_pow_right (by omega) (by omega : b + 1 ≤ n + 2 + (b + 2))).trans hN
  exact projectedChartFromBank_contents hb B input R direction hChart W.width (wordSumSchedule
    q).width
    (projectionCoordinateBank_coeff hq hb ho hi hl hN P hP hR direction stride hPower S input hRead)
    hCount hCoeff hOrder hWidth hCapacity slot e bit

end RelativizedClasses
