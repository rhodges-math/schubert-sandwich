import SchubertSandwich.Paper.PieriBlockRecognition
import SchubertSandwich.Paper.PieriRelativeRead
import SchubertSandwich.Encodings.FinitePermutationOrbitFP
import SchubertSandwich.Encodings.PermutationCodeFP
import SchubertSandwich.RelativizedClasses.DecisionBridge

/-! # Polynomial-time recognition of single-cycle Pieri inputs -/

namespace Sandwich

open Encodings Complexity

private theorem pieriCodeChecks_iff (z : List Bool) (h : ValidPermutationTriple z) :
    (PieriProductCheck (inputDimension z) (fun i => boundedTripleEntry (inputDimension z) 1 i z) ∧
      OneCycleOfSize (inputDimension z) (pieriExpectedSupport z) (pieriRelativeEntry z)) ↔
    IsSingleCyclePieri (inputPermutation 0 z h) (inputPermutation 1 z h)
      (inputPermutation 2 z h) := by
  have hv (i : Fin (inputDimension z)) :
      boundedTripleEntry (inputDimension z) 1 i.val z = (inputPermutation 1 z h i).val :=
    (parsedPermutation_apply _ _ _ (validPermutationTriple_list z h 1) i).symm
  rw [pieriProductCheck_iff (inputPermutation 1 z h) _ hv,
    oneCycleOfSize_iff ((inputPermutation 0 z h)⁻¹ * inputPermutation 2 z h) _
      (pieriRelativeEntry_eq z h), pieriExpectedSupport_eq z h]
  rfl

/-- The one-line column condition and the bounded relative orbit determine the input restriction. -/
theorem singleCyclePieriCode_fpPred : FPPred SingleCyclePieriCode := by
  have hZ := paperTripleToInternal_mem_FP
  have hZ' := mem_FP_comp pairFst_mem_FP hZ
  have hN := inputDimension_unary hZ
  let row (code : List Bool) (i : ℕ) :=
    let z := paperTripleToInternal code
    boundedTripleEntry (inputDimension z) 1 i z
  have hrowEntry : UnaryFn (fun z => row (pairFst z) (pairSnd z).length) :=
    boundedTripleEntry_unary hZ' (inputDimension_unary hZ') (UnaryFn.const 1) UnaryFn.index
  have hrow := pieriProductCheck_fp (V := row) hN hrowEntry
  let rel (code : List Bool) (i : ℕ) := pieriRelativeEntry (paperTripleToInternal code) i
  have hrelEntry : UnaryFn (fun z => rel (pairFst z) (pairSnd z).length) :=
    pieriRelativeEntry_unary hZ' UnaryFn.index
  have hcycle := oneCycleOfSize_fpPred (values := rel) hN (pieriExpectedSupport_unary hZ) hrelEntry
  refine (paperTripleValid_fpPred.and (hrow.and hcycle)).of_iff fun code => ?_
  constructor
  · rintro ⟨h, hchecks⟩
    exact ⟨h, (pieriCodeChecks_iff _ (validPermutationTriple_translation h)).mp hchecks⟩
  · rintro ⟨h, hinput⟩
    exact ⟨h, (pieriCodeChecks_iff _ (validPermutationTriple_translation h)).mpr hinput⟩

/-- Single-cycle Pieri inputs form a deterministic polynomial-time language. -/
theorem singleCyclePieriCode_mem_P : {code | SingleCyclePieriCode code} ∈ P :=
  RelativizedClasses.mem_P_of_fpPred singleCyclePieriCode_fpPred

end Sandwich
