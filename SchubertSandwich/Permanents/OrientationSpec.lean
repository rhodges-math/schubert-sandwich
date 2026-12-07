import SchubertSandwich.Permanents.OrientationInputBounds
import SchubertSandwich.Permanents.OrientationTypedRecord

/-! # Correctness of the polynomial-time orientation construction -/

noncomputable section

namespace Permanents

open Complexity Complexity.SAT Encodings
open scoped Classical BigOperators

/-- The complete graph code has the exact addresses and indegree targets of the subdivision. -/
theorem satOrientation_spec :
    satOrientationCode ∈ FP ∧
    ∀ (N : ℕ) (F : CNF) (hwidth : CNFInWidth N F), CNFThree F → ∀ s > 0,
      let system := exactlyOneClauseSystem N F hwidth
      let V := system.OrientationVertex s ⊕ system.OrientationEdge s
      let E := system.OrientationEdge s × Bool
      let endpoints := subdivisionEndpoints (system.orientationEndpoints s)
      let target := subdivisionTarget (system.orientationTargets s)
      let code := satOrientationCode (pair (boundedCNFCode N F) (List.replicate s true))
      let left := pairFst code
      let right := pairFst (pairSnd code)
      let targets := pairSnd (pairSnd code)
      Function.Injective endpoints ∧
      (∀ edge, ∃ x y, endpoints edge = (Sum.inl x, Sum.inr y)) ∧
      (∑ vertex, target vertex) = Nat.card E ∧
      (∀ vertex, target vertex ≤ 2 ∧ target vertex ≤ orientationDegree endpoints vertex ∧
        orientationDegree endpoints vertex - target vertex ≤ 2) ∧
      Nat.ModEq (2 ^ s) (orientationCount endpoints target) (countCNF N F) ∧
      (pairFst left).length = Nat.card E ∧ (pairFst right).length = Nat.card E ∧
      (pairFst targets).length = Nat.card V ∧
      ∃ (vIndex : V ≃ Fin (Nat.card V)) (eIndex : E ≃ Fin (Nat.card E)),
        (∀ edge,
          naturalRecordAt (Nat.card V) left (eIndex edge).val = (vIndex (endpoints edge).1).val ∧
          naturalRecordAt (Nat.card V) right (eIndex edge).val = (vIndex (endpoints edge).2).val) ∧
        ∀ vertex, naturalRecordAt 2 targets (vIndex vertex).val = target vertex := by
  refine ⟨satOrientationCode_mem_FP, ?_⟩
  intro n f hwidth hthree s hs
  dsimp only
  obtain ⟨hinj, hparts, hsum, hdegree, hcount⟩ := satOrientationModel_spec n f hwidth s hs
  refine ⟨hinj, hparts, hsum, hdegree, hcount, ?_⟩
  simp only [satOrientationCode, Function.comp_apply, satOrientationWire_code n f hthree s]
  exact subdivisionRecord_readback (exactlyOneCNF n f).1 (exactlyOneCNF n f).2
    (exactlyOneCNF_inWidth n f hwidth) s (fun v => (hdegree (.inl v)).1)

end Permanents
