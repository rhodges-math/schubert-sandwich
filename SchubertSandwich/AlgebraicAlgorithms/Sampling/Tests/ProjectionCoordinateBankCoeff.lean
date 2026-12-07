import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.ProjectionCoordinateBank
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.ProjectionCoordinateWorkerRead
import SchubertSandwich.AlgebraicAlgorithms.Sampling.Tests.ProjectedChart.FromBank

/-! # The chart numerator and denominator follow one coefficient bank -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial Complexity

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))
private abbrev RawResultant (n b : ℕ) :=
  MvPolynomial (Option (Fin (n + 1))) (Polynomial (Polynomial (MvPolynomial (Fin b) ℤ)))

/-- Every coordinate includes its full word-sum bank. -/
theorem projectionCoordinateWorker_width_ge (q n count base outer inner lift direction slot : ℕ) :
    2 ^ q * (wordSumSchedule q).width ≤
      (projectionCoordinateWorker q n count base outer inner lift direction slot).width :=
  (projectionCoordinateWorker q n count base outer inner lift direction slot).resultCount_le

/-- The result of all projected coordinate circuits can be read with a common stride. -/
theorem projectionCoordinateBank_coeff {q n b base outer inner lift : ℕ} (hq : 0 < q)
    (hb : 1 < base) (ho : outer < base) (hi : inner < base) (hl : lift < base)
    (hN : base ^ (n + 2 + (b + 2)) ≤ 2 ^ q) (P : RawResultant n b)
    (hP : (flattenResultant (n + 1) b P).totalDegree < base)
    (hR : (dropLiftCoefficient (nestedCoefficient P outer inner) lift).totalDegree < base)
    (direction stride : ℕ)
    (hPower : ∀ t : Fin (base ^ (n + 1)), momentProjectionExponent n base t.val < 2 ^ q)
    (S : LayerSchedule) (input : Fin S.literalCount → Bool)
    (hRead : ∀ (e : Fin (n + 2 + (b + 2)) →₀ ℕ), (∀ i, e i < base) → ∀ bit : Fin (2 ^ q),
      S.contents input S.depth (radixExponent base e * stride + bit.val) =
        modularBit ((flattenResultant (n + 1) b P).coeff e : Word q) bit)
    (slot : Option (Fin n)) (e : Fin (b + 1) →₀ ℕ) (he : ∀ i, e i < base) (bit : Fin (2 ^ q)) :
    let count := base ^ (n + 2 + (b + 2))
    let C := projectionCoordinateBank S q n count base outer inner lift direction stride
    let W := projectionCoordinateWorker q n count base outer inner lift direction 0
    let R := dropLiftCoefficient (nestedCoefficient P outer inner) lift
    C.contents input C.depth ((liftCoordinateEquiv n slot).val * W.width +
      radixExponent base e * (wordSumSchedule q).width + bit.val) =
      modularBit ((flattenUnivariate b (projectedChartSource R direction slot)).coeff e : Word
        q) bit := by
  intro count C W R
  let sum := wordSumSchedule q
  let i : Fin (2 ^ q) := ⟨radixExponent base e, (radixExponent_lt hb e he).trans_le
    ((Nat.pow_le_pow_right (by omega) (by omega : b + 1 ≤ n + 2 + (b + 2))).trans hN)⟩
  let j : Fin sum.width := bit.castLE sum.resultCount_le
  let k : Fin W.width := ⟨i.val * sum.width + j.val, (block_address_lt i j).trans_le
    (projectionCoordinateWorker_width_ge q n count base outer inner lift direction 0)⟩
  rw [Nat.add_assoc]
  refine (projectionCoordinateBank_read hb (flattenResultant (n + 1) b P) hP outer inner
    lift direction
    stride S input hRead (liftCoordinateEquiv n slot) k).trans ?_
  exact projectionCoordinateWorker_coeff hq hb ho hi hl hN P hP hR direction hPower slot e he bit

/-- Compose the projection bank with the Hasse and scale stages of the chart. -/
abbrev resultantChartFromBank (S : LayerSchedule) (q n b base outer inner lift direction stride
    m width : ℕ) :
    LayerSchedule :=
  let count := base ^ (n + 2 + (b + 2))
  let W := projectionCoordinateWorker q n count base outer inner lift direction 0
  projectedChartFromBank (projectionCoordinateBank S q n count base outer inner lift
    direction stride)
    q (n + 1) (base ^ (b + 1)) base m width W.width (wordSumSchedule q).width

end RelativizedClasses
