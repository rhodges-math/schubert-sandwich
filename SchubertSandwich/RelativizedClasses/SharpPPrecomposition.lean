import SchubertSandwich.RelativizedClasses.Padding

/-! # Polynomial preprocessing for a counting verifier -/

namespace RelativizedClasses

open Complexity Encodings

/-- A polynomial-time transformation of the counted input preserves SharpP. -/
theorem mem_SharpP_precomp {f : List Bool → ℕ} (hf : f ∈ SharpP)
    {q : List Bool → List Bool} (hq : q ∈ FP) :
    (f ∘ q) ∈ SharpP := by
  obtain ⟨p, V, hV, hc⟩ := hf
  let V' : Language := {z | pair (q (pairFst z)) (pairSnd z) ∈ V}
  have hV' : V' ∈ P := mem_P_of_fpPred ((fpPred_of_mem_P hV).comp
    (mem_FP_pair (mem_FP_comp pairFst_mem_FP hq) pairSnd_mem_FP))
  have hLen := polynomial_eval_unary p (UnaryFn.length hq)
  refine mem_SharpP_of_unary_length hLen hV' fun z => ?_
  rw [Function.comp_apply, hc]
  unfold witnessCount
  congr 1
  apply Finset.ext
  intro bits
  simp only [Finset.mem_filter, Finset.mem_univ, V', Set.mem_ofPred_eq, pairFst_pair,
    pairSnd_pair, true_and]

end RelativizedClasses
