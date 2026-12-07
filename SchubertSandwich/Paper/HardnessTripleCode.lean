import SchubertSandwich.Paper.PermutationCodes
import SchubertSandwich.Paper.RestrictedSchubert

/-! # The exact binary code of a positive-rank Schubert triple -/

noncomputable section

namespace Sandwich

open Encodings

/-- The paper code of three permutations, using one-based entries. -/
def hardnessTripleCode {n : ℕ} (triple : Fin 3 → Equiv.Perm (Fin n)) : List Bool :=
  permutationCode n (List.ofFn fun i => (triple 0 i).val + 1)
    (List.ofFn fun i => (triple 1 i).val + 1) (List.ofFn fun i => (triple 2 i).val + 1)

/-- The code declares exactly the rank of the encoded triple. -/
theorem paperRank_hardnessTripleCode {n : ℕ} (triple : Fin 3 → Equiv.Perm (Fin n)) :
    paperRank (hardnessTripleCode triple) = n :=
  paperRank_permutationCode n _ _ _ List.length_ofFn List.length_ofFn List.length_ofFn

/-- Encoding a triple with the required middle product gives a query in the restriction. -/
theorem hardnessTripleCode_nonadjacent {n : ℕ} (hn : 0 < n)
    (triple : Fin 3 → Equiv.Perm (Fin n)) (hv : IsNonadjacentSimpleProduct (triple 1)) :
    NonadjacentSchubertCode (hardnessTripleCode triple) := by
  let code := hardnessTripleCode triple
  let internal := encodeTriple (List.ofFn fun i => (triple 0 i).val)
    (List.ofFn fun i => (triple 1 i).val) (List.ofFn fun i => (triple 2 i).val)
  have htrans : paperTripleToInternal code = internal :=
    paperTripleToInternal_permutationCode hn triple
  have hvalid : PaperTripleValid code := by
    by_contra h
    have hnil : internal = [] := htrans.symm.trans (paperTripleToInternal_of_invalid h)
    have hh : ValidPermutationTriple internal := validPermutationTriple_encodeTriple_ofFn triple
    rw [hnil] at hh
    exact not_validPermutationTriple_nil hh
  refine ⟨hvalid, ?_⟩
  have hp (z : List Bool) (hz : z = internal) (h : ValidPermutationTriple z) :
      HEq (inputPermutation 1 z h) (triple 1) := by
    subst z
    exact inputPermutation_inputCode_ofFn_heq triple 1 h
  have htype (m : ℕ) (hm : m = n) (v : Equiv.Perm (Fin m)) (h : HEq v (triple 1)) :
      IsNonadjacentSimpleProduct v := by
    subst m
    rwa [eq_of_heq h]
  apply htype
  · rw [inputDimension_translation hvalid]
    exact paperRank_hardnessTripleCode triple
  · exact hp _ htrans (validPermutationTriple_translation hvalid)

end Sandwich
