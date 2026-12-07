import SchubertSandwich.Permanents.CountingCookLevinInput
import Complexitylib.Classes.P

/-!
# Literal and flat-index computations for the witness splice

Unary flat tableau indices give polynomial-time one- and two-literal clause encodings. The same
mixed-radix arithmetic computes the initial-state, head and cell indices used in the replacement.
-/

namespace Permanents

open Complexity
open Complexity.SAT
open Complexity.SAT.Tableau

/-- Encoding commutes with concatenating clause families in their original order. -/
theorem cnfEncode_flatMap {α : Type*} (values : List α) (clauses : α → CNF) :
    CNF.encode (values.flatMap clauses) =
      values.flatMap (fun value => CNF.encode (clauses value)) := by
  induction values with
  | nil => rfl
  | cons value values ih =>
      simp only [List.flatMap_cons, CNF.encode_append, ih]

/-- A list of individual clauses is encoded by concatenating its singleton formula encodings. -/
theorem cnfEncode_map {α : Type*} (values : List α) (clause : α → Clause) :
    CNF.encode (values.map clause) = values.flatMap (fun value => CNF.encode [clause value]) := by
  induction values with
  | nil => rfl
  | cons value values ih =>
      simp only [List.map_cons, CNF.encode_cons, List.flatMap_cons, ih,
        CNF.encode_nil, List.append_nil, List.append_assoc]

/-- The encoded singleton clause at a unary effective variable index is polynomial-time. -/
theorem unitClause_encode_mem_FP (sign : Bool) {index : List Bool → ℕ}
    (hindex : UnaryFn index) :
    (fun z => CNF.encode [[⟨sign, index z⟩]]) ∈ FP := by
  have hrun := ((UnaryFn.const 2).mul hindex).replicate_mem_FP true
  have hcode := Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP (constFn_mem_FP [sign, sign]) hrun)
      (constFn_mem_FP [false, true, true, false])
  refine mem_FP_of_eq hcode fun z => ?_
  simp only [CNF.encode_cons, CNF.encode_nil, Clause.encode_cons', Clause.encode_nil,
    List.append_nil, List.append_assoc, List.cons_append, List.nil_append]

/-- A disjunction of two positive unary-indexed literals has a polynomial-time clause encoding. -/
theorem binaryClause_encode_mem_FP {first second : List Bool → ℕ}
    (hfirst : UnaryFn first) (hsecond : UnaryFn second) :
    (fun z => CNF.encode [[⟨true, first z⟩, ⟨true, second z⟩]]) ∈ FP := by
  have hfirstRun := ((UnaryFn.const 2).mul hfirst).replicate_mem_FP true
  have hsecondRun := ((UnaryFn.const 2).mul hsecond).replicate_mem_FP true
  have hcode := Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP
      (Cobham.appendFn_mem_FP
        (Cobham.appendFn_mem_FP (constFn_mem_FP [true, true]) hfirstRun)
          (constFn_mem_FP [false, true, true, true])) hsecondRun)
      (constFn_mem_FP [false, true, true, false])
  refine mem_FP_of_eq hcode fun z => ?_
  simp only [CNF.encode_cons, CNF.encode_nil, Clause.encode_cons', Clause.encode_nil,
    List.append_nil, List.append_assoc, List.cons_append, List.nil_append]

/-- The existing mixed-radix flat-variable formula is polynomial-time in all unary arguments. -/
theorem flatVar_unary {A B C D tag a b c d : List Bool → ℕ}
    (hA : UnaryFn A) (hB : UnaryFn B) (hC : UnaryFn C) (hD : UnaryFn D)
    (htag : UnaryFn tag) (ha : UnaryFn a) (hb : UnaryFn b) (hc : UnaryFn c) (hd : UnaryFn d) :
    UnaryFn fun z => flatVar (A z) (B z) (C z) (D z) (tag z) (a z) (b z) (c z) (d z) :=
  ((((((htag.mul hA).add ha).mul hB).add hb).mul hC).add hc).mul hD |>.add hd

/-- The existing flat initial-state index is unary effective. -/
theorem vStateF_unary {states steps positions time state : List Bool → ℕ}
    (hstates : UnaryFn states) (hsteps : UnaryFn steps) (hpositions : UnaryFn positions)
    (htime : UnaryFn time) (hstate : UnaryFn state) :
    UnaryFn fun z => vStateF (states z) (steps z) (positions z) (time z) (state z) :=
  flatVar_unary (hsteps.add (UnaryFn.const 1)) (hstates.max (UnaryFn.const 3))
    (hpositions.add (UnaryFn.const 2)) (UnaryFn.const 4) (UnaryFn.const 0) htime hstate
      (UnaryFn.const 0) (UnaryFn.const 0)

/-- The existing flat tape-cell index is unary effective. -/
theorem vCellF_unary {states steps positions time tape position symbol : List Bool → ℕ}
    (hstates : UnaryFn states) (hsteps : UnaryFn steps) (hpositions : UnaryFn positions)
    (htime : UnaryFn time) (htape : UnaryFn tape) (hposition : UnaryFn position)
    (hsymbol : UnaryFn symbol) :
    UnaryFn fun z => vCellF (states z) (steps z) (positions z)
      (time z) (tape z) (position z) (symbol z) :=
  flatVar_unary (hsteps.add (UnaryFn.const 1)) (hstates.max (UnaryFn.const 3))
    (hpositions.add (UnaryFn.const 2)) (UnaryFn.const 4) (UnaryFn.const 2) htime htape
      hposition hsymbol

/-- The existing flat head-position index is unary effective. -/
theorem vHeadF_unary {states steps positions time tape position : List Bool → ℕ}
    (hstates : UnaryFn states) (hsteps : UnaryFn steps) (hpositions : UnaryFn positions)
    (htime : UnaryFn time) (htape : UnaryFn tape) (hposition : UnaryFn position) :
    UnaryFn fun z => vHeadF (states z) (steps z) (positions z)
      (time z) (tape z) (position z) :=
  flatVar_unary (hsteps.add (UnaryFn.const 1)) (hstates.max (UnaryFn.const 3))
    (hpositions.add (UnaryFn.const 2)) (UnaryFn.const 4) (UnaryFn.const 3) htime htape
      hposition (UnaryFn.const 0)

end Permanents
