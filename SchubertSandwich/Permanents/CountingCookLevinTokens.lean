import Complexitylib.SAT.Encoding
import Complexitylib.Classes.P.StringAccess
import Complexitylib.Classes.P.Iterate
import Complexitylib.Classes.P

/-!
# Clause boundaries in the concrete SAT stream

An aligned `10` token ends a clause; doubled literal bits and `01` literal separators cannot end
it. Bounded search and repeated suffix extraction therefore locate the start-family splice in FP.
-/

namespace Permanents

open Complexity
open Complexity.SAT

/-- The first aligned clause-separator token, or the complete token count if none occurs. -/
def clauseSeparatorIndex (code : List Bool) : ℕ :=
  (List.range (code.length / 2)).findIdx fun i =>
    decide (code[2 * i]?.getD false = true ∧ code[2 * i + 1]?.getD false = false)

/-- Remove the first complete clause, consuming a malformed separator-free word completely. -/
def clauseTail (code : List Bool) : List Bool :=
  code.drop (2 * (clauseSeparatorIndex code + 1))

/-- A leading token either ends the clause or shifts the separator index by one. -/
theorem clauseSeparatorIndex_pair (a b : Bool) (rest : List Bool) :
    clauseSeparatorIndex (a :: b :: rest) =
      if a = true ∧ b = false then 0 else clauseSeparatorIndex rest + 1 := by
  have hlength : (rest.length + 1 + 1) / 2 = rest.length / 2 + 1 := by omega
  have hread (i : ℕ) : (a :: b :: rest)[2 * (i + 1)]? = rest[2 * i]? := by
    rw [show 2 * (i + 1) = 2 * i + 2 by omega]
    rfl
  have hreadNext (i : ℕ) : (a :: b :: rest)[2 * (i + 1) + 1]? = rest[2 * i + 1]? := by
    rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega]
    rfl
  simp only [clauseSeparatorIndex, List.length_cons]
  rw [hlength, List.range_succ_eq_map, List.findIdx_cons, List.findIdx_map]
  simp only [Function.comp_def, hread, hreadNext]
  cases a <;> cases b <;> simp [Nat.add_comm]

/-- Skipping one non-clause token preserves the unread suffix after the first clause. -/
theorem clauseTail_pair (a b : Bool) (rest : List Bool) :
    clauseTail (a :: b :: rest) =
      if a = true ∧ b = false then rest else clauseTail rest := by
  rw [clauseTail, clauseSeparatorIndex_pair]
  split
  · rfl
  · have hindex : 2 * (clauseSeparatorIndex rest + 1 + 1) =
        2 * (clauseSeparatorIndex rest + 1) + 2 := by omega
    rw [hindex]
    simp only [List.drop_succ_cons, clauseTail]

/-- Doubled literal data never contains an aligned clause separator. -/
theorem clauseTail_doubleBits (bits rest : List Bool) :
    clauseTail (doubleBits bits ++ rest) = clauseTail rest := by
  induction bits with
  | nil => rfl
  | cons bit bits ih =>
      simp only [doubleBits_cons, List.cons_append, clauseTail_pair]
      cases bit <;> simpa using ih

/-- Removing one encoded clause leaves the following raw stream exactly. -/
theorem clauseTail_encode (clause : Clause) (rest : List Bool) :
    clauseTail (Clause.encode clause ++ [true, false] ++ rest) = rest := by
  induction clause with
  | nil => simp only [Clause.encode_nil, List.nil_append, List.cons_append,
      clauseTail_pair, and_self, ↓reduceIte]
  | cons literal clause ih =>
      simp only [Clause.encode_cons, List.append_assoc, clauseTail_doubleBits,
        List.cons_append, clauseTail_pair, Bool.false_eq_true, false_and, ↓reduceIte]
      simpa only [List.nil_append, List.append_assoc, List.cons_append] using ih

/-- Every extraction shortens or preserves the input length. -/
theorem clauseTail_length_le (code : List Bool) : (clauseTail code).length ≤ code.length := by
  simp only [clauseTail, List.length_drop]
  omega

/-- The first aligned clause separator is found in unary polynomial time. -/
theorem clauseSeparatorIndex_unary {code : List Bool → List Bool} (hcode : code ∈ FP) :
    UnaryFn fun z => clauseSeparatorIndex (code z) := by
  have hinput := mem_FP_comp pairFst_mem_FP hcode
  have hposition := (UnaryFn.const 2).mul UnaryFn.index
  have hzero : FPPred fun w => (code (pairFst w))[2 * (pairSnd w).length + 1]?.getD false =
      false :=
    ((FPPred.getBit hinput (hposition.add (UnaryFn.const 1))).not).of_iff
      fun _ => by simp only [Bool.not_eq_true, Function.comp_apply]
  have htest := (FPPred.getBit hinput hposition).and hzero
  refine (((UnaryFn.length hcode).div (UnaryFn.const 2)).find htest).of_eq fun z => ?_
  simp only [clauseSeparatorIndex, Function.comp_apply, pairFst_pair, pairSnd_pair,
    List.length_replicate]

/-- Removing the first encoded clause is a total polynomial-time string operation. -/
theorem clauseTail_mem_FP : clauseTail ∈ FP :=
  drop_mem_FP id_mem_FP
    ((UnaryFn.const 2).mul ((clauseSeparatorIndex_unary id_mem_FP).add (UnaryFn.const 1)))

/-- The suffix after a specified number of encoded clauses. -/
def clausesTail (code : List Bool) (count : ℕ) : List Bool := clauseTail^[count] code

/-- A bounded iterate of the total clause reader is polynomial-time. -/
theorem clausesTail_mem_FP {code : List Bool → List Bool} {count : List Bool → ℕ}
    (hcode : code ∈ FP) (hcount : UnaryFn count) :
    (fun z => clausesTail (code z) (count z)) ∈ FP := by
  have hloop := iterate_mem_FP_of_step_le clauseTail_mem_FP hcode hcount.mem_FP 0 (by
    intro z index _
    rw [Function.iterate_succ_apply']
    exact (clauseTail_length_le _).trans_eq (Nat.add_zero _).symm)
  exact mem_FP_of_eq hloop fun z => by
    simp only [clausesTail, List.length_replicate]

/-- Repeated extraction agrees with dropping complete clauses from every well-formed formula. -/
theorem clausesTail_encode (formula : CNF) (count : ℕ) (hcount : count ≤ formula.length) :
    clausesTail (CNF.encode formula) count = CNF.encode (formula.drop count) := by
  induction formula generalizing count with
  | nil =>
      have hzero : count = 0 := by simpa using hcount
      subst count
      rfl
  | cons clause formula ih =>
      cases count with
      | zero => rfl
      | succ count =>
          have htail : count ≤ formula.length := by simpa using hcount
          simpa only [CNF.encode_cons, clausesTail, Function.iterate_succ_apply,
            clauseTail_encode, List.drop_succ_cons] using ih count htail

end Permanents
