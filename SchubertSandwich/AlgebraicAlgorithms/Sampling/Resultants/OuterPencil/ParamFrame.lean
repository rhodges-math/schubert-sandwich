import SchubertSandwich.AlgebraicAlgorithms.Sampling.Resultants.OuterPencil.ChartLayout
import SchubertSandwich.AlgebraicAlgorithms.Circuits.Directory.RegisterBanks

/-! # Preserve the unnormalized parameter polynomial through the chart port -/

namespace RelativizedClasses

open PolynomialSystems MvPolynomial Complexity

private abbrev Word (q : ℕ) := ZMod (2 ^ (2 ^ q))
private abbrev RawResultant (n b : ℕ) :=
  MvPolynomial (Option (Fin (n + 1))) (Polynomial (Polynomial (MvPolynomial (Fin b) ℤ)))

/-- Only one projected polynomial prefix is carried through the Hasse port, from slot zero. -/
abbrev resultantChartParameterFrame
    (S : LayerSchedule) (q n b base outer inner lift direction stride order width : ℕ)
      : LayerSchedule :=
  let count := base ^ (n + 2 + (b + 2))
  let projectedCount := base ^ (b + 1)
  let W := projectionCoordinateWorker q n count base outer inner lift direction 0
  let P := projectionCoordinateBank S q n count base outer inner lift direction stride
  let T := projectedChartPort q (n + 1) projectedCount base order width
  let wordStride := (wordSumSchedule q).width
  P.routeInto (T.carryAlong (projectedChartPrefix q))
    (T.carryRoute (projectedChartFromBankRoute q projectedCount W.width wordStride)
      (coefficientPrefixRoute q projectedCount wordStride))

/-- Copying the raw parameter and reading its coefficients both use compact addresses. -/
theorem resultantChartParameterFrame_directory {S : List Bool → LayerSchedule}
    {q n b base outer inner lift direction stride order width : List Bool → ℕ}
      (hS : LayerDirectory S)
    (hq : UnaryFn q) (hn : UnaryFn n) (hb : UnaryFn b) (hBase : DirectoryNat base)
    (ho : DirectoryNat outer) (hi : DirectoryNat inner) (hl : DirectoryNat lift)
    (hd : DirectoryNat direction) (hs : DirectoryNat stride) (hm : DirectoryNat order)
      (hw : DirectoryNat width) :
    LayerDirectory (fun x => resultantChartParameterFrame (S x) (q x) (n x) (b x) (base x)
      (outer x) (inner x) (lift x) (direction x) (stride x) (order x) (width x)) := by
  let N := DirectoryNat.twoPow hq
  let count := hBase.powUnary ((hn.add (.const 2)).add (hb.add (.const 2)))
  let projected := hBase.powUnary (hb.add (.const 1))
  let coord := DirectoryNat.ofUnary (hn.add (.const 1))
  let worker := projectionCoordinateWorker_directory hq hn count hBase ho hi hl hd (.constant 0)
  let bank := projectionCoordinateBank_directory hS hq hn count hBase ho hi hl hd hs
  let wordStride := (wordSumDirectory hq).width
  exact bank.routeCarryAlong (projectedChartPort_directory hq coord projected hBase hm hw) (N.mul N)
    (projectedChartFromBankRoute_directory hq projected worker.width wordStride)
    (fun hf _ hj => coefficientPrefixRoute_directory (hq.comp hf) (projected.comp hf)
      (wordStride.comp hf) hj)

/-- The carried parameter does not change the chart coordinate registers. -/
theorem resultantChartParameterFrame_core (S : LayerSchedule)
    (q n b base outer inner lift direction stride order width : ℕ)
    (input : Fin S.literalCount → Bool) (wire : Fin ((n + 1) * projectedChartPrefix q)) :
    let C := resultantChartParameterFrame S q n b base outer inner lift direction stride order width
    let D := resultantChartFromBank S q n b base outer inner lift direction stride order width
    C.contents input C.depth wire.val = D.contents input D.depth wire.val := by
  intro C D
  let T := projectedChartPort q (n + 1) (base ^ (b + 1)) base order width
  have hw : wire.val < T.width := wire.isLt.trans_le T.resultCount_le
  let count := base ^ (n + 2 + (b + 2))
  let B := projectionCoordinateBank S q n count base outer inner lift direction stride
  let w := (projectionCoordinateWorker q n count base outer inner lift direction 0).width
  let s := (wordSumSchedule q).width
  let core := projectedChartFromBankRoute q (base ^ (b + 1)) w s
  let hold := coefficientPrefixRoute q (base ^ (b + 1)) s
  change (B.routeInto (T.carryAlong (projectedChartPrefix q)) (T.carryRoute core hold)).contents
    input _ wire.val = (B.routeInto T core).contents input _ wire.val
  rw [LayerSchedule.routeCarryAlong_contents, LayerSchedule.carryAlong_core _ _ _ hw]
  exact (congrFun (B.routeInto_contents T core input) wire.val).symm

/-- Read every bit of the raw projected parameter, with exact zero padding. -/
theorem resultantChartParameterFrame_parameter {q n b base outer inner lift : ℕ} (hq : 0 < q)
    (hBase : 1 < base) (ho : outer < base) (hi : inner < base) (hl : lift < base)
    (hCount : base ^ (n + 2 + (b + 2)) ≤ 2 ^ q)
    (P : RawResultant n b) (hP : (flattenResultant (n + 1) b P).totalDegree < base)
    (hR : (dropLiftCoefficient (nestedCoefficient P outer inner) lift).totalDegree < base)
    (direction stride order width : ℕ)
    (hPower : ∀ t : Fin (base ^ (n + 1)), momentProjectionExponent n base t.val < 2 ^ q)
    (S : LayerSchedule) (input : Fin S.literalCount → Bool)
    (hRead : ∀ (e : Fin (n + 2 + (b + 2)) →₀ ℕ), (∀ i, e i < base) → ∀ bit : Fin (2 ^ q),
      S.contents input S.depth (radixExponent base e * stride + bit.val) =
        modularBit ((flattenResultant (n + 1) b P).coeff e : Word q) bit)
    (hParam : let R := dropLiftCoefficient (nestedCoefficient P outer inner) lift
      (flattenUnivariate b (projectedChartSource R direction none)).totalDegree < base)
    (pos : Fin (projectedChartPrefix q)) :
    let T := projectedChartPort q (n + 1) (base ^ (b + 1)) base order width
    let C := resultantChartParameterFrame S q n b base outer inner lift direction stride order width
    let R := dropLiftCoefficient (nestedCoefficient P outer inner) lift
    C.contents input C.depth (T.width + pos.val) =
      polynomialPrefixBits (radixWordPolynomial (q := q) base
        (flattenUnivariate b (projectedChartSource R direction none))) pos := by
  intro T C R
  let count := base ^ (n + 2 + (b + 2))
  let B := projectionCoordinateBank S q n count base outer inner lift direction stride
  let w := (projectionCoordinateWorker q n count base outer inner lift direction 0).width
  let s := (wordSumSchedule q).width
  let core := projectedChartFromBankRoute q (base ^ (b + 1)) w s
  let hold := coefficientPrefixRoute q (base ^ (b + 1)) s
  change (B.routeInto (T.carryAlong _) (T.carryRoute core hold)).contents input _
    (T.width + pos.val) = _
  rw [LayerSchedule.routeCarryAlong_contents, LayerSchedule.carryAlong_retained _ _ _ le_rfl pos]
  exact coefficientPrefixRoute_eval hBase _ hParam s (B.contents input B.depth)
    (fun e he bit => by
      have h := projectionCoordinateBank_coeff hq hBase ho hi hl hCount P hP hR direction stride
        hPower S input hRead none e he bit
      let index := (liftCoordinateEquiv n none).val * w + radixExponent base e * s + bit.val
      change B.contents input B.depth index = _ at h
      have hIndex : index = radixExponent base e * s + bit.val := by
        simp only [index, show (liftCoordinateEquiv n none).val = 0 from rfl, Nat.zero_mul,
          Nat.zero_add]
      exact hIndex ▸ h)
    pos

end RelativizedClasses
