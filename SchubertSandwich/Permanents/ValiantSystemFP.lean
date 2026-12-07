import SchubertSandwich.Permanents.ValiantSystems
import SchubertSandwich.Permanents.SignedPermanentEncoding

/-! # Polynomial-time writing of the uniform XOR matrix -/

namespace Permanents

open Complexity LinearProgramming

private theorem pairedIndices_mem_FP {I J : List Bool → ℕ} (hI : UnaryFn I) (hJ : UnaryFn J) :
    (fun z => pair (pair z (List.replicate (I z) true)) (List.replicate (J z) true)) ∈ FP :=
  mem_FP_pair (mem_FP_pair id_mem_FP (hI.replicate_mem_FP true)) (hJ.replicate_mem_FP true)

private theorem pairedIndexValue_unary {F : List Bool → ℕ → ℕ → ℕ}
    (hF : UnaryFn (fun wire =>
      F (pairFst (pairFst wire)) (pairSnd (pairFst wire)).length (pairSnd wire).length))
    {I J : List Bool → ℕ} (hI : UnaryFn I) (hJ : UnaryFn J) :
    UnaryFn (fun z => F z (I z) (J z)) := by
  refine (hF.comp (pairedIndices_mem_FP hI hJ)).of_eq fun z => ?_
  simp only [pairFst_pair, pairSnd_pair, List.length_replicate]

private theorem xorPortWord_mem_FP {I J : List Bool → ℕ} (hI : UnaryFn I) (hJ : UnaryFn J)
    (hi : ∀ z, I z < 4) (hj : ∀ z, J z < 4) :
    (fun z => signedWeightWord 2 (xorPortMatrix ⟨I z, hi z⟩ ⟨J z, hj z⟩)) ∈ FP := by
  have hrow := fun i => FPPred.eq hI (UnaryFn.const i)
  have hcol := fun j => FPPred.eq hJ (UnaryFn.const j)
  have hneg := ((hrow 2).and (hcol 0)).or ((hrow 3).and (hcol 3))
  have hzero := ((hrow 0).and (hcol 2).not).or ((hrow 1).and (hcol 3).not)
  refine mem_FP_of_eq (FPPred.ite_mem_FP hneg (constFn_mem_FP (signedWeightWord 2 (-1)))
    (FPPred.ite_mem_FP hzero (constFn_mem_FP (signedWeightWord 2 0))
      (constFn_mem_FP (signedWeightWord 2 1)))) fun z => ?_
  generalize hi' : (⟨I z, hi z⟩ : Fin 4) = i
  generalize hj' : (⟨J z, hj z⟩ : Fin 4) = j
  have hxi : I z = i.val := congrArg Fin.val hi'
  have hxj : J z = j.val := congrArg Fin.val hj'
  simp only [hxi, hxj]
  fin_cases i <;> fin_cases j <;> norm_num [xorPortMatrix]

/-- One entry of the uniform XOR matrix is computable as a signed word in polynomial time. -/
theorem xorSystemEntry_word_mem_FP {V G I J : List Bool → ℕ} {A : List Bool → ℕ → ℕ → ℤ}
    {source target : List Bool → ℕ → ℕ → ℕ}
    (hV : UnaryFn V) (hG : UnaryFn G) (hI : UnaryFn I) (hJ : UnaryFn J)
    (hA : (fun wire => signedWeightWord 2
      (A (pairFst (pairFst wire)) (pairSnd (pairFst wire)).length (pairSnd wire).length)) ∈ FP)
    (hsource : UnaryFn (fun wire =>
      source (pairFst (pairFst wire)) (pairSnd (pairFst wire)).length (pairSnd wire).length))
    (htarget : UnaryFn (fun wire =>
      target (pairFst (pairFst wire)) (pairSnd (pairFst wire)).length (pairSnd wire).length)) :
    (fun z => signedWeightWord 2 (xorSystemEntry (V z) (G z) (A z) (source z) (target z)
      (I z) (J z))) ∈ FP := by
  classical
  have htwo := UnaryFn.const 2
  have hfour := UnaryFn.const 4
  have htop := htwo.mul hG
  have hmid := htop.add hV
  have hmrow := hI.sub htop
  have hbrow := hI.sub hmid
  have hbg := hbrow.div htwo
  have hbp := hbrow.mod htwo
  have hgcol := hJ.sub hV
  have hcg := hgcol.div hfour
  have hcp := hgcol.mod hfour
  have htopPort := htwo.add (hI.mod htwo)
  have htopg := (hG.sub (UnaryFn.const 1)).sub (hI.div htwo)
  have hcpBound (z : List Bool) : (J z - V z) % 4 < 4 := Nat.mod_lt _ (by decide)
  have htopPortFP := xorPortWord_mem_FP htopPort hcp (fun z => by omega) hcpBound
  have hbottomPortFP := xorPortWord_mem_FP hbp hcp (fun z => by omega) hcpBound
  have hbase : (fun z => signedWeightWord 2 (A z (I z - 2 * G z) (J z))) ∈ FP := by
    refine mem_FP_of_eq (mem_FP_comp (pairedIndices_mem_FP hmrow hJ) hA) fun z => ?_
    simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]
  have hsource' := pairedIndexValue_unary hsource hbg hbp
  have htarget' := pairedIndexValue_unary htarget hcg hcp
  have hzero := constFn_mem_FP (signedWeightWord 2 0)
  have hone := constFn_mem_FP (signedWeightWord 2 1)
  have hcolV := FPPred.lt hJ hV
  have hgExists := FPPred.lt hcg hG
  have htopEntry := FPPred.ite_mem_FP hcolV hzero
    (FPPred.ite_mem_FP (hgExists.and (FPPred.eq htopg hcg)) htopPortFP hzero)
  have hmiddleEntry := FPPred.ite_mem_FP hcolV hbase
    (FPPred.ite_mem_FP (hgExists.and (FPPred.lt hcp htwo))
      (FPPred.ite_mem_FP (FPPred.eq hmrow htarget') hone hzero) hzero)
  have hbottomEntry := FPPred.ite_mem_FP (FPPred.lt hbg hG)
    (FPPred.ite_mem_FP hcolV (FPPred.ite_mem_FP (FPPred.eq hJ hsource') hone hzero)
      (FPPred.ite_mem_FP (hgExists.and (FPPred.eq hbg hcg)) hbottomPortFP hzero)) hzero
  refine mem_FP_of_eq (FPPred.ite_mem_FP (FPPred.lt hI htop) htopEntry
    (FPPred.ite_mem_FP (FPPred.lt hI hmid) hmiddleEntry hbottomEntry)) fun z => ?_
  dsimp only [xorSystemEntry]
  split_ifs <;> rfl

/-- The full signed matrix code is a polynomial-time row-major writer. -/
theorem xorSystemMatrix_code_mem_FP {V G : List Bool → ℕ} {A : List Bool → ℕ → ℕ → ℤ}
    {source target : List Bool → ℕ → ℕ → ℕ}
    (hV : UnaryFn V) (hG : UnaryFn G)
    (hA : (fun wire => signedWeightWord 2
      (A (pairFst (pairFst wire)) (pairSnd (pairFst wire)).length (pairSnd wire).length)) ∈ FP)
    (hsource : UnaryFn (fun wire =>
      source (pairFst (pairFst wire)) (pairSnd (pairFst wire)).length (pairSnd wire).length))
    (htarget : UnaryFn (fun wire =>
      target (pairFst (pairFst wire)) (pairSnd (pairFst wire)).length (pairSnd wire).length)) :
    (fun z => signedMatrixCode (V z + 4 * G z) 2
      (xorSystemMatrix (V z) (G z) (A z) (source z) (target z))) ∈ FP := by
  let N z := V z + 4 * G z
  have hN : UnaryFn N := hV.add ((UnaryFn.const 4).mul hG)
  have hN' := hN.comp pairFst_mem_FP
  let entry z i := signedWeightWord 2
    (xorSystemEntry (V z) (G z) (A z) (source z) (target z) (i / N z) (i % N z))
  have hbase := mem_FP_comp (mem_FP_comp pairFst_mem_FP pairFst_mem_FP) pairFst_mem_FP
  have hindex := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have hcontext := mem_FP_pair (mem_FP_pair hbase hindex) pairSnd_mem_FP
  have hA' : (fun wire => signedWeightWord 2
      (A (pairFst (pairFst (pairFst wire))) (pairSnd (pairFst wire)).length
        (pairSnd wire).length)) ∈ FP := by
    refine mem_FP_of_eq (mem_FP_comp hcontext hA) fun z => ?_
    simp only [Function.comp_apply, pairFst_pair, pairSnd_pair]
  have hs' : UnaryFn (fun wire => source (pairFst (pairFst (pairFst wire)))
      (pairSnd (pairFst wire)).length (pairSnd wire).length) := by
    refine (hsource.comp hcontext).of_eq fun z => ?_
    simp only [Function.comp_apply, pairFst_pair, pairSnd_pair]
  have ht' : UnaryFn (fun wire => target (pairFst (pairFst (pairFst wire)))
      (pairSnd (pairFst wire)).length (pairSnd wire).length) := by
    refine (htarget.comp hcontext).of_eq fun z => ?_
    simp only [Function.comp_apply, pairFst_pair, pairSnd_pair]
  have hentry : (fun wire => entry (pairFst wire) (pairSnd wire).length) ∈ FP :=
    xorSystemEntry_word_mem_FP (hV.comp pairFst_mem_FP) (hG.comp pairFst_mem_FP)
      (UnaryFn.index.div hN') (UnaryFn.index.mod hN') hA' hs' ht'
  have hbody := flatMap_range_mem_FP' (e := entry) (hN.mul hN) hentry
  refine mem_FP_of_eq (packWeightedWords_mem_FP hN (UnaryFn.const 3) hbody) fun z => ?_
  rw [signedMatrixCode_eq_pack]
  apply congrArg (packWeightedWords (N z) 3)
  have hindices : (List.finRange (N z * N z)).map Fin.val = List.range (N z * N z) := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_finRange, List.length_range]
    · intro i _ _
      simp only [List.getElem_map, List.getElem_finRange, List.getElem_range, Fin.val_cast]
  rw [← hindices, List.flatMap_map]
  rfl

end Permanents
