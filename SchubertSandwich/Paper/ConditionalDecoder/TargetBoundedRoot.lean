import SchubertSandwich.RelativizedClasses.IndexedReadout.Decoder.BoundedVirtualPacket
import SchubertSandwich.Paper.ConditionalDecoder.EndpointRootPhase

/-! # Each root approximation bit reads the exact padded elimination coefficients -/

noncomputable section

namespace Sandwich

open Complexity PolynomialSystems RelativizedClasses CircuitIteration

attribute [local irreducible] RootApproximationData.literals indexedWorkerHeader
  indexedReadRequest startVirtualPacket

/-- Each virtual root literal calls the earlier elimination phase at the padded coefficient slot. -/
theorem endpointRootLiteralResolvers (program : RecordWordProgram) (record : ℕ)
    (metadata : List Bool) (resolve : List Bool → List Bool) (output : RealQEOutput)
    (factor inputWidth precision budget : ℕ)
    (clause : Fin output.length) (slot : Fin (output.get clause).length)
    (hc : clause.val < factor) (hs : slot.val < factor)
    (bounds : RenegarOutputBounds output factor inputWidth)
    (nonzero : ((output.get clause).get slot).polynomial ≠ 0)
    (width : ∀ i, integerMagnitudeWidth (((output.get clause).get slot).polynomial.coeff i) ≤
      (inputWidth + 1) * factor) (call : ℕ → List Bool)
    (hresolve : ∀ i, resolve (pair metadata i.bits) =
      true :: call (endpointCoefficientAddress factor inputWidth (clause.val * factor +
        slot.val) i))
    (hcall : ∀ j : Fin (output.outputWord factor inputWidth).length,
      program.controller.index (call j.val) = recordPhaseRank 4 record 1 ∧
        RecordEvaluatesWithin (controller := program.controller) id budget (call j.val)
          ((output.outputWord factor inputWidth).get j)) :
    let data := endpointRootData ((output.get clause).get slot).polynomial nonzero
      ((inputWidth + 1) * factor) precision width
    IndexedPacketResolverWithin program resolve metadata (recordPhaseRank 4 record 2) budget
      data.literals.get := by
  intro data j
  let address := endpointCoefficientAddress factor inputWidth (clause.val * factor +
    slot.val) j.val
  have hread := endpointCoefficientAddress_spec output factor inputWidth precision clause
    slot hc hs bounds nonzero width j.val j.isLt
  rw [List.getElem?_eq_getElem j.isLt] at hread
  obtain ⟨fits, value⟩ := List.getElem?_eq_some_iff.mp hread
  let i : Fin (output.outputWord factor inputWidth).length := ⟨address, fits⟩
  have hr := hcall i
  refine Or.inr ⟨call address, hresolve _, ?_, ?_⟩
  · change program.controller.index (call i.val) < _
    rw [hr.1]
    exact recordPhaseRank_call (by decide : 1 < 4) (Or.inr ⟨rfl, by decide⟩)
  · have exactBit : (output.outputWord factor inputWidth).get i = data.literals.get j := value
    rw [← exactBit]
    exact hr.2

end Sandwich
