import SchubertSandwich.Permanents.BoundedCNFRead

/-! # Tautological clauses for unused witness variables

The clause writer tests occurrence in the encoded circuit formula. It adds one
tautology for each unused input variable without introducing any gate variables.
-/

namespace Permanents

open Complexity Complexity.SAT LinearProgramming

private def UnusedVariable (bits : List Bool) (i : ℕ) : Prop :=
  ∀ c < cnfClauseCount bits, ∀ j < cnfClauseLength bits c, (cnfReadLit bits c j).var ≠ i

private instance (bits : List Bool) (i : ℕ) : Decidable (UnusedVariable bits i) := by
  unfold UnusedVariable
  infer_instance

private def witnessTautology (i : ℕ) : Clause := [⟨true, i⟩, ⟨false, i⟩]

private def unusedVariableClause (bits : List Bool) (i : ℕ) : CNF :=
  if UnusedVariable bits i then [witnessTautology i] else []

/-- One tautology for each witness variable missing from the circuit clauses. -/
def unusedWitnessClauses (formula : CNF) (inputs : ℕ) : CNF :=
  (List.range inputs).flatMap (unusedVariableClause formula.encode)

private theorem witnessTautology_eval (a : Assignment) (i : ℕ) :
    (witnessTautology i).eval a = true := by
  simp only [witnessTautology, Clause.eval, Lit.eval, List.any_cons, List.any_nil, Bool.or_false]
  cases a.get i <;> rfl

private theorem unusedVariableClause_eval (a : Assignment) (bits : List Bool) (i : ℕ) :
    (unusedVariableClause bits i).eval a = true := by
  unfold unusedVariableClause
  split_ifs
  · simp only [CNF.eval_cons, witnessTautology_eval, CNF.eval_nil, Bool.and_self]
  · exact CNF.eval_nil _

private theorem unusedWitnessClauses_eval (a : Assignment) (formula : CNF) (inputs : ℕ) :
    (unusedWitnessClauses formula inputs).eval a = true := by
  simp only [unusedWitnessClauses, CNF.eval, List.all_flatMap, List.all_eq_true]
  intro i _
  exact List.all_eq_true.mp (unusedVariableClause_eval a formula.encode i)

/-- Adding the tautologies preserves the satisfying assignments at the same declared width. -/
def satisfyingAssignmentPadWitness (formula : CNF) (inputs width : ℕ) :
    FiniteSatisfyingAssignment width (formula ++ unusedWitnessClauses formula inputs) ≃
      FiniteSatisfyingAssignment width formula :=
  Equiv.subtypeEquivRight fun bits => by
    simp only [CNF.eval_append, unusedWitnessClauses_eval, Bool.and_true]

private theorem unusedVariable_fpPred {F : List Bool → List Bool} {I : List Bool → ℕ}
    (hF : F ∈ FP) (hI : UnaryFn I) : FPPred fun z => UnusedVariable (F z) (I z) := by
  have hF' := mem_FP_comp pairFst_mem_FP hF
  have hF'' := mem_FP_comp pairFst_mem_FP hF'
  have hI' := hI.comp pairFst_mem_FP
  have hread := cnfReadLit_FP hF'' (UnaryFn.index.comp pairFst_mem_FP) UnaryFn.index
  have hinner := FPPred.forall_lt (cnfClauseLength_unary hF' UnaryFn.index)
    (FPPred.eq hread.index (hI'.comp pairFst_mem_FP)).not
  refine (FPPred.forall_lt (cnfClauseCount_unary hF) hinner).of_iff fun z => ?_
  simp only [UnusedVariable, Function.comp_apply, pairFst_pair, pairSnd_pair, List.length_replicate]

private theorem witnessTautology_code_mem_FP {I : List Bool → ℕ} (hI : UnaryFn I) :
    (fun z => CNF.encode [witnessTautology (I z)]) ∈ FP := by
  have hrun := ((UnaryFn.const 2).mul hI).replicate_mem_FP true
  have hhead := Cobham.appendFn_mem_FP (constFn_mem_FP [true, true]) hrun
  have hmid := Cobham.appendFn_mem_FP hhead (constFn_mem_FP [false, true, false, false])
  have htail := Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP hmid hrun)
    (constFn_mem_FP [false, true, true, false])
  refine mem_FP_of_eq htail fun z => ?_
  simp only [witnessTautology, CNF.encode_cons, CNF.encode_nil, Clause.encode_cons',
    Clause.encode_nil, List.append_nil, List.append_assoc, List.cons_append, List.nil_append]

/-- The witness-variable occurrence check and tautology writer are polynomial-time. -/
theorem unusedWitnessClauses_code_mem_FP {f : List Bool → CNF} {N : List Bool → ℕ}
    (hF : (fun z => (f z).encode) ∈ FP) (hN : UnaryFn N) :
    (fun z => (unusedWitnessClauses (f z) (N z)).encode) ∈ FP := by
  have hu := unusedVariable_fpPred (mem_FP_comp pairFst_mem_FP hF) UnaryFn.index
  have hentry : (fun y =>
      (unusedVariableClause (f (pairFst y)).encode (pairSnd y).length).encode) ∈ FP := by
    refine mem_FP_of_eq (FPPred.ite_mem_FP hu
      (witnessTautology_code_mem_FP UnaryFn.index) (constFn_mem_FP [])) fun y => ?_
    simp only [Function.comp_apply, unusedVariableClause]
    split_ifs <;> rfl
  exact mem_FP_of_eq (flatMap_range_mem_FP hentry hN.mem_FP) fun z => by
    simp only [unusedWitnessClauses, cnfEncode_flatMap, pairFst_pair, pairSnd_pair,
      List.length_replicate]

end Permanents
