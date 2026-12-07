import SchubertSandwich.Paper.ConditionalEndpointDegreeExecute
import SchubertSandwich.Paper.ConditionalEndpointRootExecute
import SchubertSandwich.Paper.ConditionalEndpointResultExecute
import SchubertSandwich.Paper.ConditionalEndpointRootModes

/-! # Evaluating the selected polynomial and root inside EndpointBit -/

namespace Sandwich

open Complexity PolynomialSystems RelativizedClasses

variable {q k : ℕ} (elimination : TM q) (roots : TM k) (b : Polynomial ℕ)
  (geometry : ℕ) (allow : List Bool → ℕ) (rootConstant rootPower : ℕ) (A : Set ℕ)

local notation "endpointController" => OracleRecordProgram.withOracle
  (endpointProgram elimination roots b geometry allow rootConstant rootPower) A

/-- A selected root supplies the signed approximant after the exact descending degree scan. -/
theorem endpointProgram_selected_evaluates (context : List Bool) (output : RealQEOutput)
    (factor width precision budget : ℕ) (clause : Fin output.length)
    (slot : Fin (output.get clause).length) (hc : clause.val < factor) (hs : slot.val < factor)
    (bounds : RenegarOutputBounds output factor width)
    (nonzero : ((output.get clause).get slot).polynomial ≠ 0)
    (fitsCoefficients : ∀ i, integerMagnitudeWidth (((output.get clause).get
      slot).polynomial.coeff i) ≤
      (width + 1) * factor)
    (root : Fin (endpointRootData ((output.get clause).get slot).polynomial nonzero
      ((width + 1) * factor) precision fitsCoefficients).degree)
    (request : DyadicBitRequest) :
    let D := endpointRootData ((output.get clause).get slot).polynomial nonzero ((width + 1) *
      factor)
      precision fitsCoefficients
    let raw := (D.neffRealNumerators root).1
    let shape := endpointRootCircuitShape D root
    let space := rootConstant * D.parameterSize ^ rootPower
    let coefficient := pair context (pair factor.bits (pair width.bits (clause.val * factor +
      slot.val).bits))
    let rootFields := pair precision.bits root.val.bits
    let base := pair coefficient rootFields
    let metadata := pair coefficient (pair rootFields request.code)
    let magnitude := (width + 1) * factor
    let eval := RecordEvaluatesWithin (controller := (endpointController).controller) id budget
    let call := fun i : ℕ => endpointQEPhase elimination b allow (pair context i.bits)
    (∀ i : Fin (output.outputWord factor width).length,
      (endpointController).controller.index (call i.val) = recordPhaseRank 4 0 1 ∧
        eval (call i.val) ((output.outputWord factor width).get i)) →
    (∀ j : Fin D.numeratorBits,
      DecidesBitWithin roots (indexedReadRequest (true :: shape) j.val D.literals)
        (raw.natAbs.testBit j.val) space) →
    DecidesBitWithin roots (indexedReadRequest (false :: shape) (D.bitIndex root false 0)
      D.literals)
      (decide (raw < 0)) space →
    (∀ mode, ∀ j < D.numeratorBits,
      let address := if mode then j else D.bitIndex root false 0
      let header := indexedWorkerHeader (mode :: shape) address
      6 * (header.length + D.literals.length.size + space) + 2 * coefficient.length + 24 +
        windowStateWidth k (Fintype.card roots.Q) (space + 3) ≤ budget) →
    (∀ degree ≤ factor, ∀ cursor ≤ magnitude, ∀ seen,
      (degreeScanFrame 0 degree magnitude cursor metadata seen).length ≤ budget) →
    (∀ cursor ≤ D.numeratorBits, ∀ done scan mode bit,
      (endpointResultFrame base D.degree D.numeratorBits cursor done scan mode bit).length ≤
        budget) →
    eval (degreeScanFrame 0 factor magnitude 0 metadata false) (request.read raw (precision + 2))
      := by
  intro D raw shape space coefficient rootFields base metadata magnitude eval call
    eliminationReads
    magnitudeRun signRun rootCharge degreeCharge resultCharge
  have numeratorFits : raw.natAbs < 2 ^ D.numeratorBits :=
    D.neffRealNumerators_spec.2.2.2 root false
  have rootEval (mode : Bool) (j : ℕ) (hj : j < D.numeratorBits) (answer : Bool)
      (decided : DecidesBitWithin roots
        (indexedReadRequest (mode :: shape) (if mode then j else D.bitIndex root false 0)
          D.literals)
        answer space) :
      let child := endpointRootCall roots rootConstant rootPower (pair base (pair D.degree.bits
        (mode :: j.bits)))
      (endpointController).controller.index child < recordPhaseRank 4 0 3 ∧ eval child answer := by
    intro child
    refine ⟨?_, ?_⟩
    · change Nat.fromBitsLE ((endpointController).index child) < _
      rw [endpointProgram_index]
      have call := endpointRootCall_spec roots rootConstant rootPower context factor width
        (clause.val * factor + slot.val) D root rfl mode j
      change child = _ at call
      rw [call]
      unfold startIndexedPhase
      rw [phasedRecordIndex_spec]
      decide
    · exact endpointRootCall_evaluates elimination roots b allow rootConstant rootPower
        (endpointProgramBoot b geometry)
        (endpointProgramAction elimination roots b allow rootConstant rootPower)
          endpointProgramResume
        A context output factor width precision budget clause slot hc hs bounds nonzero
          fitsCoefficients
        eliminationReads root mode j answer decided (rootCharge mode j hj)
  have sign := rootEval false 0 (by change 0 < _ + _ + 5; omega) (decide (raw < 0)) signRun
  have magnitudeBit (j : ℕ) (hj : j < D.numeratorBits) :=
    rootEval true j hj (raw.natAbs.testBit j) (magnitudeRun ⟨j, hj⟩)
  have result := endpointProgram_result_evaluates elimination roots b geometry allow rootConstant
    rootPower A context factor width (clause.val * factor + slot.val) precision root.val D.degree
      budget
    raw request numeratorFits resultCharge sign magnitudeBit
  exact endpointProgram_degree_evaluates elimination roots b geometry allow rootConstant rootPower A
    context output factor width precision root.val budget clause slot hc hs bounds nonzero request
    (request.read raw (precision + 2)) eliminationReads degreeCharge result

end Sandwich
