import SchubertSandwich.Encodings.PermutationCodeFP

/-! # Writing a rank and three indexed lists of permutation entries -/

namespace Encodings

open Complexity LinearProgramming

/-- Writing one list of positive tokens from an indexed unary value is polynomial-time. -/
theorem positiveListCode_range_mem_FP {N : List Bool → ℕ} {F : List Bool → ℕ → ℕ}
    (hN : UnaryFn N) (hF : UnaryFn (fun z => F (pairFst z) (pairSnd z).length)) :
    (fun z => positiveListCode ((List.range (N z)).map (F z))) ∈ FP := by
  have h := flatMap_range_mem_FP' (e := fun z i => positiveIntCode (F z i))
    hN (positiveIntCode_mem_FP hF)
  exact mem_FP_of_eq h fun z => by rw [positiveListCode, List.flatMap_map]

/-- Three rank-length lists of unary entries give a polynomial-time external triple writer. -/
theorem permutationCode_mem_FP {N : List Bool → ℕ} {U V W : List Bool → ℕ → ℕ}
    (hN : UnaryFn N) (hU : UnaryFn (fun z => U (pairFst z) (pairSnd z).length))
    (hV : UnaryFn (fun z => V (pairFst z) (pairSnd z).length))
    (hW : UnaryFn (fun z => W (pairFst z) (pairSnd z).length)) :
    (fun z => permutationCode (N z)
      ((List.range (N z)).map (U z)) ((List.range (N z)).map (V z))
        ((List.range (N z)).map (W z))) ∈ FP := by
  have hu := positiveListCode_range_mem_FP hN hU
  have hv := positiveListCode_range_mem_FP hN hV
  have hw := positiveListCode_range_mem_FP hN hW
  exact mem_FP_of_eq (Cobham.appendFn_mem_FP (positiveIntCode_mem_FP hN)
    (Cobham.appendFn_mem_FP hu (Cobham.appendFn_mem_FP hv hw))) fun z => by
    simp only [permutationCode, positiveListCode, List.flatMap_append, List.append_assoc]

end Encodings
