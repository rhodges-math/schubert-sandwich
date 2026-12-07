import SchubertSandwich.Paper.ConditionalEndpointProgramSpec
import SchubertSandwich.Paper.ConditionalDecoder.BoundedDegreeExecution
import SchubertSandwich.Paper.ConditionalDecoder.EndpointDegreeAddress

/-! # Find the selected polynomial's degree from its padded coefficients -/

namespace Sandwich

open Complexity PolynomialSystems RelativizedClasses

variable {q k : ℕ} (elimination : TM q) (roots : TM k) (b : Polynomial ℕ)
  (geometry : ℕ) (allow : List Bool → ℕ) (rootConstant rootPower : ℕ) (A : Set ℕ)

local notation "endpointController" => OracleRecordProgram.withOracle
  (endpointProgram elimination roots b geometry allow rootConstant rootPower) A

private theorem degreeController_action (metadata : List Bool) (width degree cursor : ℕ)
    (seen : Bool) :
    let frame := degreeScanFrame 0 degree width cursor metadata seen
    (endpointController).action frame =
      degreeScanAction (endpointScanDegreeCall elimination b allow) endpointFoundDegree frame := by
  intro frame
  have tag := (degreeScanFrame_payload 0 degree width cursor metadata seen).2
  dsimp only [degreeScanFrame] at tag
  dsimp only [frame, degreeScanFrame]
  rw [endpointProgram_mainAction, endpointProgramAction, tag]
  rfl

private theorem degreeController_resume (metadata : List Bool) (width degree cursor : ℕ)
    (seen bit : Bool) :
    let request := pair (degreeScanFrame 0 degree width cursor metadata seen) [bit]
    (endpointController).resume request = degreeScanResume request := by
  intro request
  have tag := (degreeScanFrame_payload 0 degree width cursor metadata seen).2
  dsimp only [degreeScanFrame] at tag
  dsimp only [request, degreeScanFrame]
  rw [endpointProgram_mainResume, endpointProgramResume, pairFst_pair, tag]
  rfl

private theorem endpointResult_startRank (context : List Bool)
    (factor width slot precision root degree : ℕ) (request : DyadicBitRequest) :
    let coeff := pair context (pair factor.bits (pair width.bits slot.bits))
    let metadata := pair coeff (pair (pair precision.bits root.bits) request.code)
    (endpointController).controller.index (endpointFoundDegree (pair metadata degree.bits)) =
      recordPhaseRank 4 0 3 := by
  dsimp only
  simp only [RecordWordProgram.controller, endpointProgram_index]
  rw [endpointFoundDegree_spec context factor width slot precision root degree request]
  cases request with
  | sign => exact phasedRecordIndex_spec true true _ _
  | digit pos =>
    simp only
    split <;> exact phasedRecordIndex_spec true true _ _

/-- At a present atom of the elimination output, the degree search passes its exact degree
to the root phase, using only addresses in the padded output. -/
theorem endpointProgram_degree_evaluates (context : List Bool)
    (output : RealQEOutput) (factor width precision root budget : ℕ)
    (clause : Fin output.length) (slot : Fin (output.get clause).length)
    (hc : clause.val < factor) (hs : slot.val < factor)
    (bounds : RenegarOutputBounds output factor width)
    (nonzero : ((output.get clause).get slot).polynomial ≠ 0)
    (request : DyadicBitRequest) (answer : Bool) :
    let atom := (output.get clause).get slot
    let address := clause.val * factor + slot.val
    let coefficient := pair context (pair factor.bits (pair width.bits address.bits))
    let metadata := pair coefficient (pair (pair precision.bits root.bits) request.code)
    let magnitude := (width + 1) * factor
    let eval := RecordEvaluatesWithin (controller := (endpointController).controller) id budget
    let call := fun i : ℕ => endpointQEPhase elimination b allow (pair context i.bits)
    (∀ i : Fin (output.outputWord factor width).length,
      (endpointController).controller.index (call i.val) = recordPhaseRank 4 0 1 ∧
        eval (call i.val) ((output.outputWord factor width).get i)) →
    (∀ degree ≤ factor, ∀ cursor ≤ magnitude, ∀ seen,
      (degreeScanFrame 0 degree magnitude cursor metadata seen).length ≤ budget) →
    eval (endpointFoundDegree (pair metadata atom.polynomial.natDegree.bits)) answer →
    eval (degreeScanFrame 0 factor magnitude 0 metadata false) answer := by
  intro atom address coefficient metadata magnitude eval call reads fits result
  have h := bounds.2.2 atom (List.mem_flatten.mpr
    ⟨output.get clause, List.get_mem output clause, List.get_mem (output.get clause) slot⟩)
  have lead : (atom.polynomial.coeff atom.polynomial.natDegree).natAbs < 2 ^ magnitude := by
    have size := h.2 atom.polynomial.natDegree
    exact abs_lt_two_pow_of_width size
  refine recordEvaluatesWithin_degreeScan endpointController (endpointScanDegreeCall elimination b
    allow)
    endpointFoundDegree 0 budget metadata atom.polynomial nonzero h.1 lead
    (fun d i seen => degreeController_action elimination roots b geometry allow rootConstant
      rootPower A
      metadata magnitude d i seen)
    (fun d i seen bit => degreeController_resume elimination roots b geometry allow rootConstant
      rootPower A
      metadata magnitude d i seen bit)
    (endpointProgram_index elimination roots b geometry allow rootConstant rootPower A) fits
    (endpointResult_startRank elimination roots b geometry allow rootConstant rootPower A context
      factor width address precision root _ request) ?_ answer result
  intro degree hd i
  let position := endpointCoefficientAddress factor width address
    (degree * (magnitude + 1) + (i.val + 1))
  have code := endpointDegreeAddress_spec output factor width clause slot hc hs hd i
  change (output.outputWord factor width)[position]? =
    some (signedCoefficientBit (atom.polynomial.coeff degree) (i.val + 1)) at code
  obtain ⟨within, read⟩ := List.getElem?_eq_some_iff.mp code
  have proper := reads ⟨position, within⟩
  have worker : endpointScanDegreeCall elimination b allow
      (pair metadata (pair degree.bits i.val.bits)) = call position := by
    simp only [call, position, magnitude, endpointScanDegreeCall, endpointDegreeCoefficientCall,
      endpointCoefficientCall, metadata, coefficient, pairFst_pair, pairSnd_pair,
        Nat.fromBitsLE_bits]
  rw [worker]
  exact ⟨proper.1.trans_lt (by decide), read ▸ proper.2⟩

end Sandwich
