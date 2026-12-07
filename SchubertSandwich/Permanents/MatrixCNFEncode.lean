import SchubertSandwich.Permanents.MatrixCNFGates
import SchubertSandwich.Permanents.CountingCookLevinEmit
import SchubertSandwich.Permanents.ValiantFormulaFields

/-! # Polynomial-time emission of Boolean clauses

Signs are one-bit outputs and variable positions have unary budgets. The same emitter writes
the matching constraints and the fixed-size clauses for an OR gate.
-/

namespace Permanents

open Complexity Complexity.SAT LinearProgramming

/-- A clause is encoded as the concatenated framed encodings of its literals. -/
theorem clauseEncode_map {α : Type*} (indices : List α) (read : α → Lit) :
    Clause.encode (indices.map read) = indices.flatMap (fun i => Clause.encode [read i]) := by
  induction indices with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.map_cons, Clause.encode_cons, Clause.encode_nil, List.flatMap_cons,
      List.append_nil, List.append_assoc, ih]

/-- Both fields of a literal can be computed in the unary-variable encoding. -/
structure LiteralFn (literal : List Bool → Lit) : Prop where
  /-- The sign is a one-bit polynomial-time result. -/
  sign : (fun s => [(literal s).sign]) ∈ FP
  /-- The variable index can be produced in unary. -/
  index : UnaryFn (fun s => (literal s).var)

/-- A literal with constant sign and a unary effective index is effective. -/
theorem LiteralFn.mkIndex (sign : Bool) {i : List Bool → ℕ} (hi : UnaryFn i) :
    LiteralFn (fun z => ⟨sign, i z⟩) :=
  ⟨constFn_mem_FP [sign], hi⟩

/-- Reading a selected literal from the canonical wire is a polynomial-time operation. -/
theorem LiteralFn.read {F : List Bool → List Bool} {J : List Bool → ℕ}
    (hF : F ∈ FP) (hJ : UnaryFn J) :
    LiteralFn (fun z => ⟨cnfLiteralSign (F z) (J z), cnfLiteralVariable (F z) (J z)⟩) :=
  ⟨cnfLiteralSign_mem_FP hF hJ, cnfLiteralVariable_unary hF hJ⟩

/-- Branching on a polynomial-time test preserves the two effective fields. -/
theorem LiteralFn.ite {test : List Bool → Prop} [DecidablePred test]
    {a b : List Bool → Lit} (ht : FPPred test) (ha : LiteralFn a) (hb : LiteralFn b) :
    LiteralFn (fun z => if test z then a z else b z) := by
  refine ⟨mem_FP_of_eq (FPPred.ite_mem_FP ht ha.sign hb.sign) ?_,
    (UnaryFn.ite ht ha.index hb.index).of_eq ?_⟩ <;>
    intro z <;> by_cases h : test z <;> simp [h]

/-- Negating a literal changes only its sign field. -/
theorem LiteralFn.neg {l : List Bool → Lit} (hl : LiteralFn l) :
    LiteralFn (fun z => ⟨!(l z).sign, (l z).var⟩) :=
  ⟨mem_FP_of_eq (notBitFn_mem_FP hl.sign)
    (fun _ => notBit_singleton _), hl.index⟩

/-- The framed literal, including its delimiter, has polynomial-time encoding. -/
theorem LiteralFn.encode {l : List Bool → Lit} (hl : LiteralFn l) :
    (fun z => Clause.encode [l z]) ∈ FP := by
  have hrun := ((UnaryFn.const 2).mul hl.index).replicate_mem_FP true
  have hp := Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP hl.sign hl.sign) hrun
  apply mem_FP_of_eq (Cobham.appendFn_mem_FP hp (constFn_mem_FP [false, true]))
  intro z
  simp only [Clause.encode_cons', Clause.encode_nil, List.append_nil, List.cons_append,
    List.nil_append]

/-- Three effective inputs and outputs suffice to write the three gate clauses. -/
theorem orGateClauses_encode_mem_FP {out : List Bool → ℕ} {a b : List Bool → Lit}
    (hout : UnaryFn out) (ha : LiteralFn a) (hb : LiteralFn b) :
    (fun z => CNF.encode (orGateClauses (out z) (a z) (b z))) ∈ FP := by
  have hp := (LiteralFn.mkIndex true hout).encode
  have hn := (LiteralFn.mkIndex false hout).encode
  have hd := constFn_mem_FP [true, false]
  have hleft := Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP ha.neg.encode hp) hd
  have hright := Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP hb.neg.encode hp) hd
  have hcomb := Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP ha.encode hb.encode) hn) hd
  apply mem_FP_of_eq (Cobham.appendFn_mem_FP hleft (Cobham.appendFn_mem_FP hright hcomb))
  intro z
  simp only [orGateClauses, CNF.encode_cons, CNF.encode_nil, Clause.encode_cons,
    Clause.encode_nil, List.append_assoc, List.append_nil]
  rfl

end Permanents
