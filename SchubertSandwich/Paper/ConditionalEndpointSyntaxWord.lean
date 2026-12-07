import SchubertSandwich.Paper.ConditionalEndpointFormulaSize

/-! # The polynomial-size Boolean suffix of the endpoint formula -/

namespace Sandwich

open Complexity PolynomialSystems RelativizedClasses

/-- Serialize the leading constant tests and the shared and signed chart tests. -/
def endpointSlabSyntaxWord (free gates d : ℕ) : List Bool :=
  let constants := d * 4 + 1
  let eqs := gates + (1 + d)
  let choices := d * 2
  let shared := free * 2 + (free * 2 + d * 3) + 1
  let atoms := constants + (choices * eqs + shared)
  qeNodeWord atoms 4 0 ++ qeConjunctionWords atoms constants id ++
    slabSyntaxTailWord atoms constants eqs choices shared

/-- The Boolean suffix only materializes a polynomial number of short nodes. -/
theorem endpointSlabSyntaxWord_mem_FP {F G D : List Bool → ℕ}
    (hf : UnaryFn F) (hg : UnaryFn G) (hd : UnaryFn D) :
    (fun x => endpointSlabSyntaxWord (F x) (G x) (D x)) ∈ FP := by
  let k := (hd.mul (.const 4)).add (.const 1)
  let e := hg.add ((UnaryFn.const 1).add hd)
  let c := hd.mul (.const 2)
  let f := hf.mul (.const 2)
  let s := (f.add (f.add (hd.mul (.const 3)))).add (.const 1)
  let a := k.add ((c.mul e).add s)
  exact Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP (qeNodeWord_mem_FP a (.const 0) 4)
      (qeConjunctionWords_mem_FP a k (atom := fun _ j => j) UnaryFn.index))
    (slabSyntaxTailWord_mem_FP a k e c s)

/-- The literal reader's compact suffix is exactly the syntax of the elimination formula. -/
theorem endpointSlabSyntaxWord_spec {ι : Type*} {f d : ℕ} (p : TargetRationalProgram ι)
    (free : ι ≃ Fin f) :
    endpointSlabSyntaxWord f p.size d = formulaWord (endpointSlabSyntax (d := d) p free) := by
  let order := endpointSlabAtomOrder (d := d) p free
  let atoms := d * 4 + 1 + (d * 2 * (p.size + (1 + d)) + (f * 2 + (f * 2 + d * 3) + 1))
  unfold endpointSlabSyntaxWord endpointSlabSyntax
  simp only [qeFormulaWord_conj]
  have first : qeConjunctionWords atoms (d * 4 + 1) id = formulaWord (SignFormula.conjoin
      (List.ofFn (order ∘ Sum.inl ∘ (endpointConstantOrder d).symm))) := by
    apply qeConjunctionWords_eq
    intro j
    change (endpointConstantOrder d ((endpointConstantOrder d).symm j)).val = j.val
    rw [Equiv.apply_symm_apply]
  have rest : slabSyntaxTailWord atoms (d * 4 + 1) (p.size + (1 + d)) (d * 2)
      (f * 2 + (f * 2 + d * 3) + 1) = formulaWord (orderedSlabSyntax p (order ∘ Sum.inr)
        (slabEquationOrder p.size d) (slabSharedOrder free d) (slabNormalOrder d)) := by
    refine slabSyntaxTailWord_spec p (order ∘ Sum.inr) (slabEquationOrder p.size d)
      (slabSharedOrder free d) (slabNormalOrder d) ?_ ?_
    · intro j
      change d * 4 + 1 + (slabAtomOrder free p (.inr ((slabSharedOrder free d).symm j))).val = _
      rw [slabSharedOrdinal, Equiv.apply_symm_apply]
      omega
    · intro c j
      change d * 4 + 1 + (slabAtomOrder free p
        (.inl ((slabNormalOrder d).symm c, (slabEquationOrder p.size d).symm j))).val = _
      rw [orderedSignedAtom_vals, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      omega
  rw [first, rest]
  simp only [order, qeNodeWord, List.append_assoc]

end Sandwich
