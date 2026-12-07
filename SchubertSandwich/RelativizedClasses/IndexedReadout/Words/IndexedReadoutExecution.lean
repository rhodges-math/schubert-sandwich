import SchubertSandwich.RelativizedClasses.IndexedReadout.Words.ReadoutWordStep
import Mathlib.Data.List.Chain

/-! # A bounded finite word run for one indexed output -/

namespace RelativizedClasses

/-- Every stage of the depth-first execution fits the same frame and wire-address bounds. -/
theorem indexedReadout_execution (circuit : ParallelBitCircuit) (shape : List Bool)
    (literals : Fin circuit.literalCount → Bool) (index : Fin circuit.resultCount) :
    let first : ParallelReadState circuit.width :=
      .read circuit.depth (Fin.castLE circuit.resultCount_le index) []
    ∃ tail,
      (first :: tail).IsChain
        (fun old new => circuit.readStep literals old = some new ∧
          indexedReadoutWordStep old.code (circuit.readoutAnswer literals old) = new.code) ∧
      (first :: tail).getLast (List.cons_ne_nil _ _) = .ret (circuit.eval literals index) [] ∧
      ∀ state ∈ first :: tail, state.LayersFit circuit.depth ∧
        state.code.length ≤
          12 * (circuit.depth + 1) * circuit.addressSpace shape.length := by
  let first : ParallelReadState circuit.width :=
    .read circuit.depth (Fin.castLE circuit.resultCount_le index) []
  obtain ⟨tail, chain, ends⟩ :=
    List.exists_isChain_cons_of_relationReflTransGen (circuit.readTrace_eval literals index)
  refine ⟨tail, ?_, ends, ?_⟩
  · exact chain.imp fun _ _ step => ⟨step.1, indexedReadoutWordStep_eq step.1⟩
  · have inFrame : ∀ state ∈ first :: tail,
        state.stackLength ≤ circuit.depth ∧ state.LayersFit circuit.depth :=
      chain.induction _ _
        (fun _ _ step saved => ⟨step.2.2, circuit.readStep_layersFit step.1 saved.2⟩)
        (fun _ => by simp [ParallelReadState.stackLength, ParallelReadState.LayersFit])
    intro state member
    obtain ⟨depthBound, addresses⟩ := inFrame state member
    have lengthBound := state.code_length_le addresses
    have frameBound : 12 + 4 * circuit.depth.size + 2 * circuit.width.size ≤
        12 * circuit.addressSpace shape.length := by
      unfold ParallelBitCircuit.addressSpace
      omega
    refine ⟨addresses, lengthBound.trans ?_⟩
    calc
      _ ≤ (circuit.depth + 1) * (12 * circuit.addressSpace shape.length) :=
        Nat.mul_le_mul (Nat.succ_le_succ depthBound) frameBound
      _ = _ := by ac_rfl

end RelativizedClasses
