import SchubertSandwich.Permanents.CountingCookLevinEmit
import SchubertSandwich.RelativizedClasses.WitnessCardinality

/-! # Enlarging a finite SAT domain without changing its count

Variables added to the declared finite domain are fixed to false by negative unit clauses.
Reading an assignment beyond its original width already returns false, so the original
formula is evaluated identically, even if it mentions variables beyond that width.
-/

namespace Permanents

open Complexity Complexity.SAT RelativizedClasses

private def variablePadding (width upper : ℕ) : CNF :=
  (List.range (upper - width)).map fun j => [⟨false, width + j⟩]

/-- Extend the formula by one negative unit for each newly declared variable. -/
def extendCNFVariables (width upper : ℕ) (formula : CNF) : CNF :=
  formula ++ variablePadding width upper

private theorem padding_eval (width upper : ℕ) (a : Assignment) :
    (variablePadding width upper).eval a = true ↔
      ∀ j < upper - width, a.get (width + j) = false := by
  simp [variablePadding, CNF.eval, List.all_eq_true, Clause.eval, Lit.eval]

private abbrev SatisfyingLists (width : ℕ) (formula : CNF) :=
  {bits : List Bool // bits.length = width ∧ CNF.eval bits formula = true}

private def finiteSatisfyingLists (width : ℕ) (formula : CNF) :
    FiniteSatisfyingAssignment width formula ≃ SatisfyingLists width formula := by
  refine (Equiv.subtypeEquivRight ?_).trans
    (exactWitnessListsEquiv width _ (fun _ h => h.1))
  intro bits
  simp only [List.length_ofFn, true_and]

private theorem drop_eq_false_padding {width upper : ℕ} {a : List Bool}
    (hlen : a.length = upper)
    (hzero : ∀ j < upper - width, Assignment.get a (width + j) = false) :
    a.drop width = List.replicate (upper - width) false := by
  apply List.ext_getElem
  · rw [List.length_drop, hlen, List.length_replicate]
  · intro i hi _
    have hdrop : i < upper - width := by simpa only [List.length_drop, hlen] using hi
    have hbound : width + i < a.length := by omega
    have hz := hzero i hdrop
    simp only [Assignment.get, List.getElem?_eq_getElem hbound, Option.getD_some] at hz
    simpa only [List.getElem_drop, List.getElem_replicate, Nat.add_comm] using hz

private theorem extended_list_splits {width upper : ℕ} {formula : CNF}
    (a : SatisfyingLists upper (extendCNFVariables width upper formula)) :
    a.val.take width ++ List.replicate (upper - width) false = a.val := by
  have hs := a.property.2
  change CNF.eval a.val (formula ++ variablePadding width upper) = true at hs
  rw [CNF.eval_append, Bool.and_eq_true] at hs
  rw [← drop_eq_false_padding a.property.1 ((padding_eval _ _ _).mp hs.2)]
  exact List.take_append_drop width a.val

private def paddingListsEquiv {width upper : ℕ} (h : width ≤ upper) (formula : CNF) :
    SatisfyingLists width formula ≃ SatisfyingLists upper (extendCNFVariables width upper formula)
    where
  toFun a := ⟨a.val ++ List.replicate (upper - width) false, by
    refine ⟨by rw [List.length_append, List.length_replicate, a.property.1]; omega, ?_⟩
    rw [extendCNFVariables, CNF.eval_append, Bool.and_eq_true, CNF.eval_append_replicate_false]
    refine ⟨a.property.2, (padding_eval _ _ _).mpr fun j _ => ?_⟩
    rw [Assignment.get_append_replicate_false, Assignment.get,
      List.getElem?_eq_none (by rw [a.property.1]; omega)]
    rfl⟩
  invFun a := ⟨a.val.take width, by
    refine ⟨by rw [List.length_take, a.property.1, min_eq_left h], ?_⟩
    have he := a.property.2
    change CNF.eval a.val (formula ++ variablePadding width upper) = true at he
    rw [CNF.eval_append, Bool.and_eq_true] at he
    have hsame := CNF.eval_append_replicate_false (a.val.take width) (upper - width) formula
    rw [extended_list_splits a] at hsame
    exact hsame.symm.trans he.1⟩
  left_inv a := by
    apply Subtype.ext
    change (a.val ++ List.replicate (upper - width) false).take width = a.val
    calc
      _ = (a.val ++ List.replicate (upper - width) false).take a.val.length :=
        congrArg (fun i => (a.val ++ List.replicate (upper - width) false).take i) a.property.1.symm
      _ = a.val := List.take_left
  right_inv a := Subtype.ext (extended_list_splits a)

/-- Extending a finite assignment by its unique false suffix preserves the satisfying count. -/
theorem countCNF_extend {width upper : ℕ} (h : width ≤ upper) (formula : CNF) :
    countCNF upper (extendCNFVariables width upper formula) = countCNF width formula := by
  let e := (finiteSatisfyingLists width formula).trans
    ((paddingListsEquiv h formula).trans (finiteSatisfyingLists _ _).symm)
  exact Fintype.card_congr e.symm

/-- The enlarged width covers every variable of the original formula and all padding units. -/
theorem extendCNFVariables_var_lt (width : ℕ) (formula : CNF)
    {c : Clause} {l : Lit}
    (hc : c ∈ extendCNFVariables width (width + formula.encode.length + 1) formula)
    (hl : l ∈ c) : l.var < width + formula.encode.length + 1 := by
  rcases List.mem_append.mp hc with hc | hc
  · have h₁ := Clause.var_le_maxVar hl
    have h₂ := CNF.clause_maxVar_le_maxVar hc
    have h₃ := CNF.maxVar_le_encode_length formula
    omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hc
    obtain rfl := List.mem_singleton.mp hl
    have h := List.mem_range.mp hi
    change width + i < width + formula.encode.length + 1
    omega

/-- A unary extension width and a polynomial-time formula encoder give polynomial-time padding. -/
theorem extendCNFVariables_encode_mem_FP {W U : List Bool → ℕ} {F : List Bool → CNF}
    (hW : UnaryFn W) (hU : UnaryFn U) (hF : (fun z => (F z).encode) ∈ FP) :
    (fun z => (extendCNFVariables (W z) (U z) (F z)).encode) ∈ FP := by
  have hindex := (hW.comp pairFst_mem_FP).add UnaryFn.index
  have hunit := unitClause_encode_mem_FP false hindex
  have hpad := flatMap_range_mem_FP hunit (hU.sub hW)
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP hF hpad) fun z => ?_
  simp only [extendCNFVariables, variablePadding, CNF.encode_append, cnfEncode_map,
    pairFst_pair, pairSnd_pair, List.length_replicate]

end Permanents
