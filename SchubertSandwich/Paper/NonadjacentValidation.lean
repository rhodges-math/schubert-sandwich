import SchubertSandwich.Paper.DescentProductCorrectness
import SchubertSandwich.Encodings.PermutationCodeFP
import SchubertSandwich.Paper.NonadjacentCharacterization

/-! # Polynomial-time recognition of the restricted Schubert inputs -/

noncomputable section

namespace Sandwich

open Complexity Encodings

private theorem neighborEntriesCheck_iff (z : List Bool) (h : ValidPermutationTriple z) :
    neighborEntriesCheck z ↔ NeighborInvolution (inputPermutation 1 z h) := by
  let v := inputPermutation 1 z h
  have hentry (i : Fin (inputDimension z)) : secondPermutationEntry z i.val = (v i).val := rfl
  constructor
  · intro hcheck i
    have hi := hcheck i.val i.isLt
    rw [hentry i, hentry (v i)] at hi
    exact ⟨hi.1, hi.2.1, Fin.ext hi.2.2⟩
  · intro hcheck i hi
    let index : Fin (inputDimension z) := ⟨i, hi⟩
    have hfirst : secondPermutationEntry z i = (v index).val := hentry index
    have hback := hentry (v index)
    have h := hcheck index
    rw [hfirst, hback]
    exact ⟨h.1, h.2.1, congrArg Fin.val h.2.2⟩

private theorem descentProductCheck_iff (z : List Bool) (h : ValidPermutationTriple z) :
    descentProductCheck z ↔ NeighborInvolution (inputPermutation 1 z h) :=
  (descentProductCheck_iff_neighborEntries (validPermutationTriple_list z h 1).2.1).trans
    (neighborEntriesCheck_iff z h)

/-- Valid triples with a product of nonadjacent simple reflections are recognized in FP. -/
theorem nonadjacentSchubertCode_fpPred : FPPred NonadjacentSchubertCode := by
  apply (paperTripleValid_fpPred.and (descentProductCheck_fpPred.comp
    paperTripleToInternal_mem_FP)).of_iff
  intro code
  constructor
  · rintro ⟨valid, hcheck⟩
    have hinternal := validPermutationTriple_translation valid
    exact ⟨valid, (simpleProduct_iff_neighborInvolution _).mpr
      ((descentProductCheck_iff (paperTripleToInternal code) hinternal).mp hcheck)⟩
  · rintro ⟨valid, hproduct⟩
    have hinternal := validPermutationTriple_translation valid
    exact ⟨valid, (descentProductCheck_iff (paperTripleToInternal code) hinternal).mpr
      ((simpleProduct_iff_neighborInvolution _).mp hproduct)⟩

end Sandwich
