import SchubertSandwich.AlgebraicAlgorithms.Renegar.Output.BooleanStackAtomFrame
import SchubertSandwich.AlgebraicAlgorithms.Renegar.Coefficients.InitContents

/-! # The normalized Renegar metadata feeds the Boolean source contract -/

namespace RelativizedClasses

open PolynomialSystems

private theorem qeBooleanStackRelationLiteral (input : RealQEFormula) (degree width : ℕ)
    (i : Fin input.atomCount) (bit : Fin 3) :
    let shape := input.shape degree width
    (input.inputWord degree width)[i.val * shape.atomStride + bit.val]? =
      some ((signTag (input.sign i)).testBit bit.val) := by
  intro shape
  let vars := quantifiedVariableCount input.blocks + 1
  let radix := degree + 1
  let atom (j : Fin input.atomCount) :=
    fixedNatBits 3 (signTag (input.sign j)) ++ (List.ofFn (fun k : Fin (radix ^ vars) =>
      signedBits width ((input.polynomial j).coeff (denseMonomial vars radix k)))).flatten
  let entries := List.ofFn (fun j : Fin input.atomCount => j)
  have hAtom (j : Fin input.atomCount) : (atom j).length = shape.atomStride := by
    simp only [atom, List.length_append, fixedNatBits, List.length_ofFn, List.length_flatten,
      List.map_ofFn,
      Function.comp_def, signedBits, List.length_cons, List.ofFn_const, List.sum_replicate_nat]
    rfl
  have hFlat : entries.flatMap atom = (List.ofFn atom).flatten := by
    simp [entries, List.flatMap_def, List.map_ofFn, Function.comp_def]
  have hLen : (entries.flatMap atom).length = input.atomCount * shape.atomStride := by
    rw [hFlat]
    simp only [List.length_flatten, List.map_ofFn, Function.comp_def, hAtom, List.ofFn_const,
      List.sum_replicate_nat]
  have hBit : bit.val < shape.atomStride := bit.isLt.trans_le (Nat.le_add_right _ _)
  let b : Fin shape.atomStride := ⟨bit.val, hBit⟩
  have hIndex : i.val * shape.atomStride + bit.val < (entries.flatMap atom).length := by
    rw [hLen]
    exact block_address_lt i b
  have hi : entries[i.val]? = some i := by
    dsimp only [entries]
    rw [List.getElem?_ofFn, dite_eq_left i.isLt]
  change ((List.ofFn atom).flatten ++ formulaWord input.formula)[i.val * shape.atomStride +
    bit.val]? = _
  rw [← hFlat, List.getElem?_append_left hIndex, qe_getElem?_flatMap_stride _ _ _ hAtom _ _ hBit,
    hi,
    Option.bind_some]
  have hTag : bit.val < (fixedNatBits 3 (signTag (input.sign i))).length := by
    simpa only [fixedNatBits, List.length_ofFn] using bit.isLt
  dsimp only [atom]
  rw [List.getElem?_append_left hTag, fixedNatBits, List.getElem?_ofFn, dite_eq_left bit.isLt]

/-- A relocated copy of the normalized metadata has the exact two source fields. -/
theorem qeBooleanStackReads_of_metadata (input : RealQEFormula) (row : Fin input.atomCount
    → SignType)
    (read : ℕ → Bool) (metadata signs degree width : ℕ)
    (hMeta : ∀ k : Fin (renegarImportRetained (input.shape degree width)),
      read (metadata + k.val) = renegarRetainedBits input degree width k)
    (hSign : ∀ (i : Fin input.atomCount) (bit : Fin 2),
      read (qeBooleanStackSignAddress signs i.val bit.val) = recoverySignCode (row i) bit) :
    QEBooleanStackReads input row read metadata signs where
  relation i bit := by
    let shape := input.shape degree width
    let pos : Fin (renegarImportRetained shape) :=
      ⟨i.val * 3 + bit.val, (block_address_lt i bit).trans_le (Nat.le_add_right _ _)⟩
    change read (metadata + pos.val) = _
    rw [hMeta pos]
    have hpos : pos.val < shape.atomCount * 3 := block_address_lt i bit
    change ((input.inputWord degree width)[renegarImportMetadataAddress shape pos.val]?).getD
      false = _
    rw [renegarImportMetadataAddress, ite_eq_left hpos,
      show pos.val / 3 = i.val from block_address_div i bit,
      show pos.val % 3 = bit.val from block_address_mod i bit, qeBooleanStackRelationLiteral input
        degree width i bit]
    rfl
  instructionBit node bit := by
    let shape := input.shape degree width
    let pos : Fin (renegarImportRetained shape) :=
      ⟨shape.atomCount * 3 + (node.val * shape.nodeStride + bit.val), Nat.add_lt_add_left
        (block_address_lt node bit) _⟩
    change read (metadata + pos.val) = _
    rw [hMeta pos]
    have hpos : ¬ pos.val < shape.atomCount * 3 := Nat.not_lt.mpr (Nat.le_add_right _ _)
    have hsub : pos.val - shape.atomCount * 3 = node.val * shape.nodeStride + bit.val :=
      Nat.add_sub_cancel_left _ _
    change ((input.inputWord degree width)[renegarImportMetadataAddress shape pos.val]?).getD
      false = _
    rw [renegarImportMetadataAddress, ite_eq_right hpos, hsub,
      input.inputWord_booleanNode degree width node.val bit.val bit.isLt,
      SignFormula.prefixNodeAt_instruction,
      List.getElem?_eq_getElem (show node.val < input.formula.prefixInstructions.length from by
        simpa only [SignFormula.prefixInstructions_length] using node.isLt)]
    rfl
  sign := hSign

end RelativizedClasses
