import SchubertSandwich.AlgebraicAlgorithms.Neff.Projection.Squarefree.Multiplicity
import SchubertSandwich.AlgebraicAlgorithms.Arithmetic.Words.Integer.GcdDepth

/-! # Unary depth and binary width for the integral multiplicity circuit -/

namespace RelativizedClasses

open Complexity

private theorem squarefreeMaskedDepth (q bits : ℕ) : (maskedBankSchedule q bits).depth = q + 2 := by
  change (0 + (1 + q)) + (1 + 0) = _
  omega

private theorem squarefreeDegreeMask_depth (q : ℕ) : (parallelDegreeMask q).depth = 2 * q + 6 := by
  change q + (1 + (0 + (1 + (0 + (1 + q) + 2)))) + (1 + 0) = _
  omega

private theorem squarefreeDegreeMaskDepth_unary {q : List Bool → ℕ} (hq : UnaryFn q) :
    UnaryFn (fun x => (parallelDegreeMask (q x)).depth) :=
  (((UnaryFn.const 2).mul hq).add (.const 6)).of_eq fun x => (squarefreeDegreeMask_depth (q x)).symm

private theorem squarefreeQuotientDepth_unary {q size : List Bool → ℕ} (hq : UnaryFn q)
    (hs : DirectoryNat size) : UnaryFn (fun x => (squarefreeQuotientSchedule (q x) (size
      x)).depth) := by
  let c := UnaryFn.const
  let det := PolynomialSystems.Berkowitz.berkowitzDeterminantDepth_unary hq hs
  let mask := squarefreeDegreeMaskDepth_unary hq
  apply (((det.add (c 11)).add mask).add (hq.add hq)).of_eq
  intro x
  let Q := q x
  let D := (PolynomialSystems.Berkowitz.berkowitzDeterminantSchedule Q (size x)).depth
  let m := (parallelDegreeMask Q).depth
  change D + 11 + m + (Q + Q) =
    ((0 + (1 + (0 + (1 + ((0 + (1 + (0 + (1 + D)))) + (1 + 0)))))) +
      (1 + ((0 + (1 + m)) + (1 + 0)))) +
      (1 + (maskedBankSchedule (Q + Q) (2 ^ Q * 2 ^ Q)).depth)
  rw [squarefreeMaskedDepth]
  omega

private theorem squarefreeDerivativeDepth_unary {q order : List Bool → ℕ} (hq : UnaryFn q) :
    UnaryFn (fun x => (parallelDerivativeSchedule (q x) (order x)).depth) := by
  let source := fun x => bitSource (2 ^ q x * 2 ^ q x)
  let route := fun x => wordProductFactorRoute (q x) (derivativeFactorGate (q x) (order x))
  have hz : UnaryFn (fun x => (source x).depth) := UnaryFn.const 0
  exact (wordProductSumsDepth_unary hq hz route).add ((UnaryFn.const 1).add (.const 0))

private theorem squarefreeDerivativeLeafDepth_unary {q size order : List Bool → ℕ} (hq : UnaryFn q)
    (hs : DirectoryNat size) : UnaryFn (fun x => (derivativeLeafSchedule (q x) (size x)
      (order x)).depth) :=
  ((UnaryFn.const 0).add ((UnaryFn.const 1).add (squarefreeDerivativeDepth_unary hq))).add
    ((UnaryFn.const 1).add (integerGcdDepth_unary hq hs))

private theorem squarefreeRawDepth_unary {q size : List Bool → ℕ} (hq : UnaryFn q)
    (hs : DirectoryNat size) : UnaryFn (fun x => (integerSquarefreeRawSchedule (q x) (size
      x)).depth) := by
  let c := UnaryFn.const
  let source := fun x => bitSource (2 ^ q x * 2 ^ q x)
  let mask := fun x => parallelDegreeMask (q x)
  let D := fun x => derivativeLeafSchedule (q x) (size x) 1
  let hd := squarefreeDerivativeLeafDepth_unary (order := fun _ => 1) hq hs
  let hm := parallelPairDepth_unary (A := mask) (B := source) (squarefreeDegreeMaskDepth_unary hq)
    (c 0)
  let hf := parallelPairDepth_unary (A := D) (B := fun x => (mask x).parallelPair (source x)) hd hm
  have hg : UnaryFn (fun x => (squarefreeDivisorSchedule (q x) (size x)).depth) := hf.add
    ((c 1).add (c 3))
  let hb := parallelPairDepth_unary (A := source) (B := fun x => squarefreeDivisorSchedule (q x)
    (size x)) (c 0) hg
  exact hb.add ((c 1).add (squarefreeQuotientDepth_unary hq hs))

private theorem squarefreeIntegralScaleDepth_unary {q width : List Bool → ℕ} (hq : UnaryFn q) :
    UnaryFn (fun x => (integralScaleSchedule (q x) (width x)).depth) := by
  let c := UnaryFn.const
  let sub := ((c 2).mul hq).add (c 10)
  have hsub : UnaryFn (fun x => (wordSubtractSchedule (q x)).depth) :=
    sub.of_eq fun x => (PolynomialSystems.Berkowitz.wordSubtractSchedule_depth (q x)).symm
  let neg := (c 0).add ((c 1).add hsub)
  let both := (c 0).add ((c 1).add neg)
  let signed := (both.add ((c 1).add (c 3))).add ((c 1).add (parallelDivisionDepth_unary hq width))
  exact ((c 0).add ((c 1).add (productDepth_unary hq))).add ((c 1).add signed)

private theorem squarefreeNormalizeDepth_unary {q width degree : List Bool → ℕ} (hq : UnaryFn q) :
    UnaryFn (fun x => (squarefreeNormalizeSchedule (q x) (width x) (degree x)).depth) := by
  let c := UnaryFn.const
  have mask : UnaryFn (fun x => (maskedBankSchedule (q x) (2 ^ q x)).depth) :=
    (hq.add (c 2)).of_eq fun x => (squarefreeMaskedDepth _ _).symm
  let lead := ((c 0).add ((c 1).add (squarefreeDegreeMaskDepth_unary hq))).add ((c 1).add mask)
  let read := (c 0).add ((c 1).add lead)
  let scale := read.add ((c 1).add (squarefreeIntegralScaleDepth_unary hq (width := width)))
  exact scale.add ((c 1).add (c 0))

/-- The exact multiplicity computation has unary depth for a compact degree request. -/
theorem integerMultiplicityLayerDepth_unary {q size degree k width : List Bool → ℕ}
    (hq : UnaryFn q) (hs : DirectoryNat size) (ht : UnaryFn (fun x => (degree x).log2 + 1)) :
    UnaryFn (fun x => (integerMultiplicityLayerSchedule (q x) (size x) (degree x) (k x)
      (width x)).depth) := by
  let c := UnaryFn.const
  let order := fun x => if 0 < k x then 0 else 0
  let leaf := squarefreeDerivativeLeafDepth_unary (order := order) hq hs
  have bank := broadcastFamilyDepth_unary (A := fun x j => derivativePrefixLeafArm (q x)
    (size x) (k x) j)
    (blocks := fun x => 2 ^ ((degree x).log2 + 1)) leaf
  let pref := bank.add ((c 1).add (integerGcdTreeDepth_unary hq hs ht))
  let source := fun x => bitSource (2 ^ q x * 2 ^ q x)
  let R := fun x => integerMultiplicityRawSchedule (q x) (size x) (degree x) (k x)
  have raw : UnaryFn (fun x => (R x).depth) := pref.add ((c 1).add (squarefreeRawDepth_unary hq hs))
  have keep := parallelPairDepth_unary (A := source) (B := R) (c 0) raw
  exact keep.add ((c 1).add (squarefreeNormalizeDepth_unary hq (width := width) (degree := degree)))

end RelativizedClasses
