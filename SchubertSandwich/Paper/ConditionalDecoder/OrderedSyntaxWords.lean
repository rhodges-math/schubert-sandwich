import SchubertSandwich.Paper.ConditionalDecoder.OrderedSlabSyntax
import SchubertSandwich.Paper.ConditionalDecoder.QESyntaxNodeWords

/-! # The ordered slab syntax needs only the three short cardinalities -/

namespace Sandwich

open Complexity LinearProgramming PolynomialSystems

private def clauseWords (atoms offset equations branch : ℕ) : List Bool :=
  qeNodeWord atoms 5 0 ++ qeConjunctionWords atoms equations
    (fun j => branch * equations + j + offset)

/-- Read the slab tests when their atom numbers are shifted by a leading block. -/
def slabSyntaxTailWord (atoms offset equations choices shared : ℕ) : List Bool :=
  let alternatives := choices * equations
  qeNodeWord atoms 4 0 ++ qeConjunctionWords atoms shared (fun j => alternatives + j + offset) ++
    ((List.range choices).flatMap (clauseWords atoms offset equations) ++ qeNodeWord atoms 0 0)

private theorem clauseWords_mem_FP {Atoms O E C : List Bool → ℕ}
    (ha : UnaryFn Atoms) (ho : UnaryFn O) (he : UnaryFn E) (hc : UnaryFn C) :
    (fun z => clauseWords (Atoms z) (O z) (E z) (C z)) ∈ FP := by
  have hOffset := hc.mul he
  have hNext := (hOffset.comp pairFst_mem_FP).add (UnaryFn.length pairSnd_mem_FP)
  exact Cobham.appendFn_mem_FP (qeNodeWord_mem_FP ha (UnaryFn.const 0) 5)
    (qeConjunctionWords_mem_FP ha he (hNext.add (ho.comp pairFst_mem_FP)))

/-- The shifted syntax is produced from its short cardinalities. -/
theorem slabSyntaxTailWord_mem_FP {A O E C S : List Bool → ℕ}
    (ha : UnaryFn A) (ho : UnaryFn O) (he : UnaryFn E) (hc : UnaryFn C) (hs : UnaryFn S) :
    (fun z => slabSyntaxTailWord (A z) (O z) (E z) (C z) (S z)) ∈ FP := by
  have hAlt := hc.mul he
  have hShared := qeConjunctionWords_mem_FP (atom := fun x j => C x * E x + j + O x) ha hs
    (((hAlt.comp pairFst_mem_FP).add (UnaryFn.length pairSnd_mem_FP)).add (ho.comp pairFst_mem_FP))
  have hClause := clauseWords_mem_FP (ha.comp pairFst_mem_FP) (ho.comp pairFst_mem_FP)
    (he.comp pairFst_mem_FP) (UnaryFn.length pairSnd_mem_FP)
  have hAlts := flatMap_range_mem_FP'
    (e := fun x j => clauseWords (A x) (O x) (E x) j) hc hClause
  exact Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP (qeNodeWord_mem_FP ha (UnaryFn.const 0) 4) hShared)
    (Cobham.appendFn_mem_FP hAlts (qeNodeWord_mem_FP ha (UnaryFn.const 0) 0))

private theorem ofFn_range_map {α : Type*} (count : ℕ) (f : ℕ → α) :
    List.ofFn (fun j : Fin count => f j.val) = (List.range count).map f := by
  apply List.ext_getElem
  · simp
  · intros
    rw [List.getElem_ofFn, List.getElem_map, List.getElem_range]

/-- The compact writer gives the conjunction of atoms in its specified index order. -/
theorem qeConjunctionWords_eq {atoms n : ℕ} (a : Fin n → Fin atoms) (code : ℕ → ℕ)
    (exactCode : ∀ j, (a j).val = code j.val) :
    qeConjunctionWords atoms n code = (PolynomialSystems.formulaWord) (SignFormula.conjoin
      (List.ofFn a)) := by
  rw [qeFormulaWord_conjoin, qeConjunctionWords]
  have hmap : (List.ofFn a).map (fun (i : Fin atoms) =>
      qeNodeWord atoms 4 0 ++ qeNodeWord atoms 2 i.val) =
      (List.range n).map (fun i => qeNodeWord atoms 4 0 ++ qeNodeWord atoms 2 (code i)) := by
    rw [List.map_ofFn, ← ofFn_range_map]
    congr 1
    funext j
    simp only [Function.comp_apply, exactCode]
  simp only [List.flatMap_def, hmap]

/-- The shifted writer and the ordered elimination formula serialize the same syntax tree. -/
theorem slabSyntaxTailWord_spec {ι : Type*} {d : ℕ} (p : TargetRationalProgram ι)
    {atoms offset eqs shared choices : ℕ} (a : TargetSlabAtomLabel p d → Fin atoms)
    (e : (Fin p.size ⊕ (Unit ⊕ Fin d)) ≃ Fin eqs)
    (i : (TargetSlabWeakIndex ι d ⊕ Unit) ≃ Fin shared) (b : (Fin d × Bool) ≃ Fin choices)
    (sharedIndex : ∀ j : Fin shared, (a (.inr (i.symm j))).val = choices * eqs + j.val + offset)
    (alternativeIndex : ∀ c : Fin choices, ∀ j : Fin eqs,
      (a (.inl (b.symm c, e.symm j))).val = c.val * eqs + j.val + offset) :
    slabSyntaxTailWord atoms offset eqs choices shared = (PolynomialSystems.formulaWord)
      (orderedSlabSyntax
      p a e i b) := by
  dsimp only [slabSyntaxTailWord, orderedSlabSyntax]
  rw [qeFormulaWord_conj, qeConjunctionWords_eq (a ∘ Sum.inr ∘ i.symm)
    (fun j => choices * eqs + j + offset) sharedIndex,
    qeFormulaWord_chooseSigns]
  have hchoices : (List.range choices).flatMap (clauseWords atoms offset eqs) =
      (List.ofFn (fun c : Fin choices => List.ofFn fun j : Fin eqs =>
        a (.inl (b.symm c, e.symm j)))).flatMap
        (fun clause => qeNodeWord atoms 5 0 ++
          (PolynomialSystems.formulaWord) (SignFormula.conjoin clause)) := by
    simp only [List.flatMap_def]
    congr 1
    rw [List.map_ofFn, ← ofFn_range_map]
    congr 1
    funext c
    exact congrArg (fun tail => qeNodeWord atoms 5 0 ++ tail)
      (qeConjunctionWords_eq (fun j => a (.inl (b.symm c, e.symm j))) _ (alternativeIndex c))
  rw [hchoices]
  simp only [qeNodeWord, List.append_assoc]

end Sandwich
