import SchubertSandwich.Paper.ConditionalEndpointRootCall
import SchubertSandwich.Paper.ConditionalEndpointStack
import SchubertSandwich.Paper.ConditionalDecoder.TargetBoundedRoot

/-! # The selected root bit uses the exact padded output of the elimination phase -/

noncomputable section

namespace Sandwich

open Complexity PolynomialSystems RelativizedClasses

/-- Either mode of the root reader uses the same earlier elimination literal callbacks. -/
theorem endpointRootCall_evaluates {q k : ℕ} (elimination : TM q) (roots : TM k)
    (b : Polynomial ℕ) (qeSpace : List Bool → ℕ) (constant power : ℕ)
    (boot main resumeMain : List Bool → List Bool) (oracle : Set ℕ) (context : List Bool)
    (output : RealQEOutput) (factor inputWidth precision budget : ℕ)
    (clause : Fin output.length) (slot : Fin (output.get clause).length)
    (hc : clause.val < factor) (hs : slot.val < factor)
    (bounds : RenegarOutputBounds output factor inputWidth)
    (nonzero : ((output.get clause).get slot).polynomial ≠ 0)
    (fits : ∀ i, integerMagnitudeWidth (((output.get clause).get slot).polynomial.coeff i) ≤
      (inputWidth + 1) * factor) :
    let data := endpointRootData ((output.get clause).get slot).polynomial nonzero
      ((inputWidth + 1) * factor) precision fits
    let packed := endpointStack b elimination roots boot (endpointRootLiteralCall elimination b
      qeSpace)
      main resumeMain
    let program := packed.withOracle oracle
    let coefficient := pair context (pair factor.bits (pair inputWidth.bits
      (clause.val * factor + slot.val).bits))
    let call := fun i : ℕ => endpointQEPhase elimination b qeSpace (pair context i.bits)
    (∀ i : Fin (output.outputWord factor inputWidth).length,
        program.controller.index (call i.val) = recordPhaseRank 4 0 1 ∧
          RecordEvaluatesWithin (controller := program.controller) id budget (call i.val)
            ((output.outputWord factor inputWidth).get i)) →
    ∀ (index : Fin data.degree) (mode : Bool) (bit : ℕ) (answer : Bool),
      let shape := mode :: pair data.shape index.val.bits
      let address := if mode then bit else data.bitIndex index false 0
      let header := indexedWorkerHeader shape address
      let space := constant * data.parameterSize ^ power
      DecidesBitWithin roots (indexedReadRequest shape address data.literals) answer space →
      (6 * (header.length + data.literals.length.size + space) + 2 * coefficient.length + 24 +
        windowStateWidth k (Fintype.card roots.Q) (space + 3) ≤ budget) →
      let metadata := pair coefficient (pair precision.bits index.val.bits)
      RecordEvaluatesWithin (controller := program.controller) id budget
        (endpointRootCall roots constant power (pair metadata (pair data.degree.bits (mode ::
          bit.bits))))
        answer := by
  intro data packed program coefficient call earlier index mode bit answer shape address header
    space
    decided charge metadata
  have act (payload : List Bool) : program.action (phasedRecordFrame false true 0 payload) =
      virtualPhaseAction roots (endpointRootLiteralCall elimination b qeSpace)
        (phasedRecordFrame false true 0 payload) :=
    endpointStack_action b elimination roots boot (endpointRootLiteralCall elimination b qeSpace)
      main resumeMain oracle false true rfl 0 payload
  have resume (payload : List Bool) (value : Bool) :
      let saved := pair (phasedRecordFrame false true 0 payload) [value]
      program.resume saved = virtualPhaseResume roots saved := by
    exact phasedResumeDispatch_spec (fun _ => []) (virtualPhaseResume elimination)
      (virtualPhaseResume roots) resumeMain false true 0 payload value
  have resolve (i : ℕ) : endpointRootLiteralCall elimination b qeSpace (pair coefficient i.bits) =
      true :: call (endpointCoefficientAddress factor inputWidth (clause.val * factor + slot.val)
        i) := by
    simp only [endpointRootLiteralCall, endpointCoefficientCall, coefficient, call, pairFst_pair,
      pairSnd_pair, Nat.fromBitsLE_bits]
  have reads := endpointRootLiteralResolvers program 0 coefficient
    (endpointRootLiteralCall elimination b qeSpace) output factor inputWidth precision budget
    clause slot hc hs bounds nonzero fits call resolve earlier
  have input : DecidesBitWithin roots (header ++ List.ofFn data.literals.get) answer space := by
    rw [List.ofFn_get]
    simpa only [indexedReadRequest_eq_header] using decided
  change RecordEvaluatesWithin _ _ _ _
  have ready := endpointRootCall_spec roots constant power context factor inputWidth
    (clause.val * factor + slot.val) data index rfl mode bit
  change endpointRootCall roots constant power
    (pair metadata (pair data.degree.bits (mode :: bit.bits))) = _ at ready
  rw [ready]
  exact RecordEvaluatesWithin.of_virtualPhase program roots false true 0 header coefficient
    data.literals.get (endpointRootLiteralCall elimination b qeSpace) answer input act resume rfl
    reads (by simpa using charge)

end Sandwich
