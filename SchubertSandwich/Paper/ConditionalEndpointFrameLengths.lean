import SchubertSandwich.Paper.ConditionalEndpointFrameBound
import SchubertSandwich.Paper.ConditionalEndpointResult
import SchubertSandwich.Paper.ConditionalEndpointRootCircuit
import SchubertSandwich.Paper.ConditionalDecoder.RecordDegreeWords
import SchubertSandwich.Paper.ConditionalDecoder.RootParameterBounds

/-! # Exact binary field lengths in the EndpointBit controller -/

namespace Sandwich

open Complexity PolynomialSystems RelativizedClasses

private theorem sumSize (a b : ℕ) : (a + b).size ≤ a.size + b.size + 1 := by
  have h : max a.size b.size ≤ a.size + b.size := max_le (Nat.le_add_right _ _) (Nat.le_add_left _
    _)
  exact (size_add_bound a b).trans (Nat.add_le_add_right h _)

/-- The dense eliminated output is exponential in its values but compact in its addresses. -/
theorem endpointOutput_size_le (output : RealQEOutput) (factor width : ℕ) :
    (output.outputWord factor width).length.size ≤ 3 * factor.size +
      ((width + 1) * factor).size + 12 := by
  rw [RealQEOutput.outputWord_length_clauseStride]
  let magnitude := (width + 1) * factor
  let atomWord := (factor + 1) * (magnitude + 1)
  have hF := sumSize factor 1
  have hW := sumSize magnitude 1
  have hA := size_multiply_bound (factor + 1) (magnitude + 1)
  have hAtom : (qeOutputAtomStride factor width).size ≤ factor.size + magnitude.size + 10 := by
    unfold qeOutputAtomStride
    change (1 + (3 + atomWord)).size ≤ _
    have h₁ := sumSize 3 atomWord
    have h₂ := sumSize 1 (3 + atomWord)
    rw [Nat.size_one] at hF hW h₂
    have hThree : (3 : ℕ).size = 2 := by decide
    rw [hThree] at h₁
    change atomWord.size ≤ _ at hA
    omega
  have product := size_multiply_bound factor (qeOutputAtomStride factor width)
  have clause := sumSize 1 (factor * qeOutputAtomStride factor width)
  rw [Nat.size_one] at clause
  have all := size_multiply_bound factor (qeOutputClauseStride factor width)
  unfold qeOutputClauseStride at all ⊢
  change (factor * (1 + factor * qeOutputAtomStride factor width)).size ≤
    3 * factor.size + magnitude.size + 12
  omega

/-- The shape and its requested output index comprise the virtual machine's compact header. -/
theorem endpointIndexedHeader_length (shape : List Bool) (index : ℕ) :
    (indexedWorkerHeader shape index).length = 4 * shape.length + 2 * index.size + 6 := by
  simp only [indexedWorkerHeader, pair_length, List.length_nil, Nat.size_eq_bits_len]
  omega

/-- A serialized root shape and either output address have short binary length. -/
theorem endpointRootHeader_le (D : RootApproximationData) (root : Fin D.degree) (mode : Bool)
    {j factor width precision : ℕ} (hj : j < D.numeratorBits)
    (degreeFit : D.degree ≤ factor) (widthEq : D.coefficientBits = (width + 1) * factor)
    (precisionEq : D.precision = precision) :
    (indexedWorkerHeader (mode :: endpointRootCircuitShape D root)
      (if mode then j else D.bitIndex root false 0)).length ≤
        32 * factor.size + 20 * ((width + 1) * factor).size + 12 * precision.size + 122 := by
  let m := D.coefficientBits
  let p := D.precision
  have sD := Nat.size_le_size degreeFit
  have sr := Nat.size_le_size (root.isLt.le.trans degreeFit)
  have t := sumSize m p
  have n := sumSize (m + p) 5
  have w := sumSize (m + p) 6
  have h5 : (5 : ℕ).size = 3 := by decide
  have h6 : (6 : ℕ).size = 3 := by decide
  rw [h5] at n
  rw [h6] at w
  have sJ := (Nat.size_le_size hj.le).trans (show D.numeratorBits.size ≤ m.size + p.size + 5 by
    change (m + p + 5).size ≤ _
    omega)
  have sSign : (D.bitIndex root false 0).size ≤ root.val.size + m.size + p.size + 7 := by
    simp only [RootApproximationData.bitIndex, RootApproximationData.numeratorBits,
      Bool.toNat_false,
      Nat.add_zero, Fin.val_zero]
    have M := size_multiply_bound (2 * root.val) (m + p + 5 + 1)
    have N := size_multiply_bound 2 root.val
    have h₂ : (2 : ℕ).size = 2 := by decide
    rw [h₂] at N
    rw [show m + p + 5 + 1 = m + p + 6 by omega] at M
    change (2 * root.val * (m + p + 5 + 1)).size ≤ _
    rw [show m + p + 5 + 1 = m + p + 6 by omega]
    omega
  have shapeSize : (mode :: endpointRootCircuitShape D root).length =
      4 * D.degree.size + 4 * m.size + 2 * p.size + root.val.size + 11 := by
    simp only [endpointRootCircuitShape, RootApproximationData.shape, List.length_cons,
      pair_length, Nat.size_eq_bits_len, m, p]
    omega
  rw [endpointIndexedHeader_length, shapeSize]
  cases mode <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    rw [← widthEq, ← precisionEq] <;> change _ ≤ 32 * factor.size + 20 * m.size + 12 * p.size +
      122 <;>
    omega

/-- Compact counters and short request metadata fit every local scan frame. -/
theorem endpointScanFrames_le (b : Polynomial ℕ) (gp : ℕ) (source : List Bool)
    (start pivot root ordinal : ℕ) (request : DyadicBitRequest) :
    let A := endpointAddressBudget b gp source
    let F := endpointMachineFactor b gp source
    let W := endpointMachineWidth b source
    let C := endpointMachineMagnitude b gp source
    let μ := endpointMachinePrecision b source
    let M := endpointMachineNumeratorWidth b gp source
    let context := pair source (pair start.bits pivot.bits)
    let rootFields := pair μ.bits root.bits
    let presence := pair context (pair F.bits (pair W.bits (pair rootFields request.code)))
    start ≤ Nat.fromBitsLE (targetMachineLengthWord source) →
    pivot ≤ targetMachineDimension source →
    root ≤ F → ordinal ≤ F →
    request.code.length ≤ endpointRequestLength μ M →
    (∀ cursor ≤ F * F, ∀ skip ≤ ordinal, ∀ found,
      (endpointPresenceFrame 0 (F * F) cursor skip presence found).length ≤ 1024 * A) ∧
    (∀ slot ≤ F * F, let coefficient := pair context (pair F.bits (pair W.bits slot.bits))
      let metadata := pair coefficient (pair rootFields request.code)
      (∀ degree ≤ F, ∀ cursor ≤ C, ∀ found,
        (degreeScanFrame 0 degree C cursor metadata found).length ≤ 1024 * A) ∧
      (∀ degree ≤ F, ∀ cursor ≤ M, ∀ done scan mode bit,
        (endpointResultFrame (pair coefficient rootFields) degree M cursor done scan mode
          bit).length ≤
          1024 * A)) := by
  intro A F W C μ M context rootFields presence startFit pivotFit rootFit ordinalFit requestFit
  have hStart := Nat.size_le_size startFit
  have hPivot := Nat.size_le_size pivotFit
  have hRoot := Nat.size_le_size rootFit
  have hOrdinal := Nat.size_le_size ordinalFit
  have hSquare := size_multiply_bound F F
  have hAdd := sumSize C μ
  have hWidth := sumSize (C + μ) 5
  have num : M.size ≤ C.size + μ.size + 5 := by
    change (C + μ + 5).size ≤ _
    have hFive : (5 : ℕ).size = 3 := by decide
    rw [hFive] at hWidth
    omega
  have whole : A = source.length + (endpointMachineShape b source).wire.length +
      (endpointMachineShape b source).literalLength.size + F.size + W.size + C.size + μ.size +
      (Nat.fromBitsLE (targetMachineLengthWord source)).size + (targetMachineDimension
        source).size +
      endpointRequestLength μ M + 20 := rfl
  have ctx : context.length = 2 * source.length + 2 * start.size + pivot.size + 4 := by
    simp only [context, pair_length, Nat.size_eq_bits_len]
    omega
  have rf : rootFields.length = 2 * μ.size + root.size + 2 := by
    simp only [rootFields, pair_length, Nat.size_eq_bits_len]
    omega
  constructor
  · intro j hj skip hs found
    have jsize := Nat.size_le_size hj
    have ssize := Nat.size_le_size hs
    rw [endpointPresenceFrame_length]
    simp only [presence, pair_length, Nat.size_eq_bits_len]
    omega
  · intro slot hs coefficient metadata
    have slotSize := Nat.size_le_size hs
    have coeffLen : coefficient.length =
        2 * (context.length + F.size + W.size) + slot.size + 6 := by
      simp only [coefficient, pair_length, Nat.size_eq_bits_len]
      omega
    constructor
    · intro degree hd cursor hc seen
      have dSize := Nat.size_le_size hd
      have cSize := Nat.size_le_size hc
      rw [degreeScanFrame_length]
      simp only [metadata, pair_length]
      omega
    · intro degree hd cursor hc done scan mode bit
      have dSize := Nat.size_le_size hd
      have cSize := Nat.size_le_size hc
      rw [endpointResultFrame_length, pair_length]
      omega

end Sandwich
