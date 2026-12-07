import SchubertSandwich.Permanents.ValiantSubdivisions
import SchubertSandwich.Permanents.SignedPermanentEncoding

/-!
# Writing private subdivision vertices in polynomial time

The subdivision entry test uses only bounded index arithmetic and the original entry and target
callbacks. Its signed output word is chosen from zero, one and the original entry word.
-/

namespace Permanents

open Complexity LinearProgramming

/-- The natural-coordinate subdivision formula preserves polynomial-time signed entry writing. -/
theorem subdivisionEntry_word_mem_FP {V M I J : List Bool → ℕ}
    {A : List Bool → ℕ → ℕ → ℤ} {target : List Bool → ℕ → ℕ → ℕ}
    (hV : UnaryFn V) (hM : UnaryFn M) (hI : UnaryFn I) (hJ : UnaryFn J)
    (hA : (fun wire => signedWeightWord 2
      (A (pairFst (pairFst wire)) (pairSnd (pairFst wire)).length (pairSnd wire).length)) ∈ FP)
    (htarget : UnaryFn (fun wire =>
      target (pairFst (pairFst wire)) (pairSnd (pairFst wire)).length (pairSnd wire).length)) :
    (fun z => signedWeightWord 2 (subdivisionEntry (V z) (M z) (A z) (target z)
      (I z) (J z))) ∈ FP := by
  have hcall := mem_FP_pair (mem_FP_pair id_mem_FP (hI.replicate_mem_FP true))
    (hJ.replicate_mem_FP true)
  have hentry : (fun z => signedWeightWord 2 (A z (I z) (J z))) ∈ FP := by
    refine mem_FP_of_eq (mem_FP_comp hcall hA) fun z => ?_
    simp only [Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate, id_eq]
  have hquot := (hJ.sub hV).div (UnaryFn.const 2)
  have hrem := (hJ.sub hV).mod (UnaryFn.const 2)
  have htargetCall := mem_FP_pair (mem_FP_pair id_mem_FP (hquot.replicate_mem_FP true))
    (hrem.replicate_mem_FP true)
  have htargetValue : UnaryFn (fun z => target z ((J z - V z) / 2) ((J z - V z) % 2)) := by
    refine (htarget.comp htargetCall).of_eq fun z => ?_
    simp only [pairFst_pair, pairSnd_pair, List.length_replicate, id_eq]
  have htargetWord : (fun z => signedWeightWord 2
      (if I z = target z ((J z - V z) / 2) ((J z - V z) % 2) then 1 else 0)) ∈ FP := by
    simpa only [apply_ite] using (FPPred.eq hI htargetValue).ite_mem_FP
      (constFn_mem_FP (signedWeightWord 2 1)) (constFn_mem_FP (signedWeightWord 2 0))
  have hdiagonal : (fun z => signedWeightWord 2 (if I z = J z then 1 else 0)) ∈ FP := by
    simpa only [apply_ite] using (FPPred.eq hI hJ).ite_mem_FP
      (constFn_mem_FP (signedWeightWord 2 1)) (constFn_mem_FP (signedWeightWord 2 0))
  have hbound := hV.add ((UnaryFn.const 2).mul hM)
  have hzero := constFn_mem_FP (signedWeightWord 2 0)
  have hcode := (FPPred.lt hI hV).ite_mem_FP
    ((FPPred.lt hJ hV).ite_mem_FP hentry
      ((FPPred.lt hJ hbound).ite_mem_FP htargetWord hzero))
    ((FPPred.lt hI hbound).ite_mem_FP hdiagonal hzero)
  refine mem_FP_of_eq hcode fun z => ?_
  dsimp only [subdivisionEntry]
  repeat' split_ifs
  all_goals rfl

end Permanents
