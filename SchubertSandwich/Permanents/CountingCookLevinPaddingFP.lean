import SchubertSandwich.Permanents.CountingCookLevinEmit
import SchubertSandwich.Permanents.CountingCookLevinFlat

/-!
# Polynomial-time canonical padding clauses

Successive quotient and remainder operations recover the flat slot's digits. The active-slot
test selects precisely the indices requiring no unit; all other indices emit one negative unit.
-/

namespace Permanents

open Complexity
open Complexity.SAT
open Complexity.SAT.Tableau

/-- The active-slot test extended to natural flat indices by their radix digits. -/
def cookLevinActiveIndex (states steps positions index : ℕ) : Prop :=
  let symbol := index % 4
  let position := index / 4 % (positions + 2)
  let tape := index / 4 / (positions + 2) % max states 3
  let tag := index / 4 / (positions + 2) / max states 3 / (steps + 1)
  (tag = 0 ∧ tape < states ∧ position = 0 ∧ symbol = 0) ∨
    (tag = 2 ∧ tape < 3 ∧ position ≤ positions) ∨
    (tag = 3 ∧ tape < 3 ∧ position ≤ positions ∧ symbol = 0)

/-- The extended digit test is decided by natural arithmetic. -/
instance (states steps positions index : ℕ) :
    Decidable (cookLevinActiveIndex states steps positions index) := by
  unfold cookLevinActiveIndex
  infer_instance

/-- The natural digit test agrees with the original finite-slot test at every encoded slot. -/
theorem cookLevinActiveIndex_slot (states steps positions : ℕ)
    (slot : CookLevinSlot states steps positions) :
    cookLevinActiveIndex states steps positions
      (cookLevinSlotEquiv states steps positions slot).val ↔
      cookLevinActiveSlot states steps positions slot := by
  have hdecode := flatVar_decode (tag := slot.1.1.1.1.val)
    slot.1.1.1.2.isLt slot.1.1.2.isLt slot.1.2.isLt slot.2.isLt
  have hindex : flatVar (steps + 1) (max states 3) (positions + 2) 4
      slot.1.1.1.1.val slot.1.1.1.2.val slot.1.1.2.val slot.1.2.val slot.2.val =
        (cookLevinSlotEquiv states steps positions slot).val :=
    (cookLevinSlotEquiv_val states steps positions slot).symm
  rw [hindex] at hdecode
  simp only [cookLevinActiveIndex, hdecode.1, hdecode.2.1, hdecode.2.2.1, hdecode.2.2.2.2,
    cookLevinActiveSlot]

/-- Decoding a bounded flat index gives exactly the natural active-index predicate. -/
theorem cookLevinActiveSlot_decode (states steps positions : ℕ)
    (index : Fin (cookLevinVariableCount states steps positions)) :
    cookLevinActiveSlot states steps positions
      ((cookLevinSlotEquiv states steps positions).symm index) ↔
        cookLevinActiveIndex states steps positions index.val := by
  simpa only [Equiv.apply_symm_apply] using
    (cookLevinActiveIndex_slot states steps positions
      ((cookLevinSlotEquiv states steps positions).symm index)).symm

/-- The complete active-index test is a polynomial-time predicate on unary parameters. -/
theorem cookLevinActiveIndex_fpPred {states steps positions index : List Bool → ℕ}
    (hstates : UnaryFn states) (hsteps : UnaryFn steps) (hpositions : UnaryFn positions)
    (hindex : UnaryFn index) :
    FPPred fun z => cookLevinActiveIndex (states z) (steps z) (positions z) (index z) := by
  have hsymbol := hindex.mod (UnaryFn.const 4)
  have hposition := (hindex.div (UnaryFn.const 4)).mod (hpositions.add (UnaryFn.const 2))
  have hbase := (hindex.div (UnaryFn.const 4)).div (hpositions.add (UnaryFn.const 2))
  have htape := hbase.mod (hstates.max (UnaryFn.const 3))
  have htag := (hbase.div (hstates.max (UnaryFn.const 3))).div (hsteps.add (UnaryFn.const 1))
  have hstate := (FPPred.eq htag (UnaryFn.const 0)).and
    ((FPPred.lt htape hstates).and ((FPPred.eq hposition (UnaryFn.const 0)).and
      (FPPred.eq hsymbol (UnaryFn.const 0))))
  have hcell := (FPPred.eq htag (UnaryFn.const 2)).and
    ((FPPred.lt htape (UnaryFn.const 3)).and (FPPred.le hposition hpositions))
  have hhead := (FPPred.eq htag (UnaryFn.const 3)).and
    ((FPPred.lt htape (UnaryFn.const 3)).and ((FPPred.le hposition hpositions).and
      (FPPred.eq hsymbol (UnaryFn.const 0))))
  exact hstate.or (hcell.or hhead)

/-- The original finite padding formula has the same encoding as the natural index loop. -/
theorem cookLevinPadding_encode_range (states steps positions : ℕ) :
    CNF.encode (cookLevinPaddingCNF states steps positions) =
      (List.range (cookLevinVariableCount states steps positions)).flatMap fun index =>
        if cookLevinActiveIndex states steps positions index then []
        else CNF.encode [[⟨false, index⟩]] := by
  have hmap : (List.finRange (cookLevinVariableCount states steps positions)).map Fin.val =
      List.range (cookLevinVariableCount states steps positions) := by
    apply List.ext_getElem <;> simp
  rw [cookLevinPaddingCNF, cnfEncode_flatMap]
  simp_rw [cookLevinActiveSlot_decode]
  have heq : ∀ index : Fin (cookLevinVariableCount states steps positions),
      CNF.encode (if cookLevinActiveIndex states steps positions index.val then []
        else [[⟨false, index.val⟩]]) =
      if cookLevinActiveIndex states steps positions index.val then []
        else CNF.encode [[⟨false, index.val⟩]] := by
    intro index
    split <;> rfl
  simp_rw [heq]
  rw [← hmap, List.flatMap_map]

/-- All canonical negative padding units are emitted in polynomial time. -/
theorem cookLevinPadding_encode_mem_FP {states steps positions : List Bool → ℕ}
    (hstates : UnaryFn states) (hsteps : UnaryFn steps) (hpositions : UnaryFn positions) :
    (fun z => CNF.encode (cookLevinPaddingCNF (states z) (steps z) (positions z))) ∈ FP := by
  have hcount := ((((UnaryFn.const 4).mul (hsteps.add (UnaryFn.const 1))).mul
    (hstates.max (UnaryFn.const 3))).mul (hpositions.add (UnaryFn.const 2))).mul (UnaryFn.const 4)
  have hactive := cookLevinActiveIndex_fpPred (hstates.comp pairFst_mem_FP)
    (hsteps.comp pairFst_mem_FP) (hpositions.comp pairFst_mem_FP) UnaryFn.index
  have hbody := hactive.ite_mem_FP (constFn_mem_FP [])
    (unitClause_encode_mem_FP false UnaryFn.index)
  refine mem_FP_of_eq (flatMap_range_mem_FP hbody hcount.mem_FP) fun z => ?_
  simp only [pairFst_pair, pairSnd_pair, List.length_replicate]
  exact (cookLevinPadding_encode_range (states z) (steps z) (positions z)).symm

end Permanents
