import SchubertSandwich.Permanents.ExactlyOneGateStage

/-! # Encoding exactly-one gates in polynomial time

A width-three clause calls at most two gates. Width and variable fields
are unary, and the clause-batch scan allocates consecutive fresh indices.
-/

namespace Permanents

open Complexity Complexity.SAT LinearProgramming

private theorem exactDisjunctionFresh_unary {L : List Bool → ℕ} (hL : UnaryFn L) :
    UnaryFn (exactDisjunctionFresh ∘ L) :=
  UnaryFn.ite (FPPred.eq hL (UnaryFn.const 0)) (UnaryFn.const 1)
    ((UnaryFn.const 4).mul (hL.sub (UnaryFn.const 1)))

private theorem exactOrGate_encode_mem_FP {out : List Bool → ℕ} {x y : List Bool → Lit}
    (hout : UnaryFn out) (hx : LiteralFn x) (hy : LiteralFn y) :
    (fun z => (exactOrGate (out z) (x z) (y z)).encode) ∈ FP := by
  let zcode := (LiteralFn.mkIndex true hout).encode
  let pcode := (LiteralFn.mkIndex true (hout.add (UnaryFn.const 1))).encode
  let qcode := (LiteralFn.mkIndex true (hout.add (UnaryFn.const 2))).encode
  let rcode := (LiteralFn.mkIndex true (hout.add (UnaryFn.const 3))).encode
  let sep := constFn_mem_FP [true, false]
  have hleft := Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP hx.encode zcode) pcode) sep
  have hright := Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP hy.encode zcode) qcode) sep
  have haux := Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP pcode qcode) rcode) sep
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP hleft (Cobham.appendFn_mem_FP hright haux)) ?_
  intro z
  simp only [exactOrGate, CNF.encode_cons, CNF.encode_nil, Clause.encode_cons,
    Clause.encode_nil, List.append_assoc, List.append_nil]

private def scannedExactDisjunction (wire : List Bool) (i n : ℕ) : CNF :=
  let r := cnfClauseLength wire i
  let x := cnfReadLit wire i 0
  let y := cnfReadLit wire i 1
  let z := cnfReadLit wire i 2
  if r = 0 then exactDisjunctionClauses n []
  else if r = 1 then [[x]]
  else if r = 2 then exactOrGate n x y ++ [[exactOrOutput n]]
  else exactOrGate n x y ++ exactOrGate (n + 4) (exactOrOutput n) z ++
    [[exactOrOutput (n + 4)]]

private theorem scannedExactDisjunction_mem_FP {F : List Bool → List Bool}
    {I W : List Bool → ℕ} (hF : F ∈ FP) (hI : UnaryFn I) (hW : UnaryFn W) :
    (fun z => (scannedExactDisjunction (F z) (I z) (W z)).encode) ∈ FP := by
  have hr := cnfClauseLength_unary hF hI
  have hx := cnfReadLit_FP hF hI (UnaryFn.const 0)
  have hy := cnfReadLit_FP hF hI (UnaryFn.const 1)
  have hz := cnfReadLit_FP hF hI (UnaryFn.const 2)
  have hu := hW.add (UnaryFn.const 4)
  have hun := unitClause_encode_mem_FP false hW
  have hup := unitClause_encode_mem_FP true hW
  have hone := Cobham.appendFn_mem_FP hx.encode (constFn_mem_FP [true, false])
  have hzero := Cobham.appendFn_mem_FP hup hun
  have hgate := exactOrGate_encode_mem_FP hW hx hy
  have hnext := exactOrGate_encode_mem_FP hu (LiteralFn.mkIndex false hW) hz
  have htwo := Cobham.appendFn_mem_FP hgate hun
  have hthree := Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP hgate hnext)
    (unitClause_encode_mem_FP false hu)
  refine mem_FP_of_eq (FPPred.ite_mem_FP (FPPred.eq hr (UnaryFn.const 0)) hzero
    (FPPred.ite_mem_FP (FPPred.eq hr (UnaryFn.const 1)) hone
      (FPPred.ite_mem_FP (FPPred.eq hr (UnaryFn.const 2)) htwo hthree))) ?_
  intro z
  by_cases h₀ : cnfClauseLength (F z) (I z) = 0
  · simp [scannedExactDisjunction, h₀, exactDisjunctionClauses, CNF.encode_cons,
      CNF.encode_nil, List.append_assoc]
  by_cases h₁ : cnfClauseLength (F z) (I z) = 1
  · simp [scannedExactDisjunction, h₁, CNF.encode_cons, CNF.encode_nil]
  by_cases h₂ : cnfClauseLength (F z) (I z) = 2 <;>
    simp [scannedExactDisjunction, h₀, h₁, h₂, CNF.encode_append, exactOrOutput]

private theorem scannedExactDisjunction_encode (f : CNF) (i n : ℕ)
    (hi : i < f.length) (hr : f[i].length ≤ 3) :
    scannedExactDisjunction f.encode i n = exactDisjunctionClauses n f[i] := by
  have hlength := cnfClauseLength_encode f i hi
  have hread (k : ℕ) (hk : k < f[i].length) :=
    cnfReadLit_encode f i hi k hk
  cases hc : f[i] with
  | nil => simp [scannedExactDisjunction, hlength, hc]
  | cons x xs =>
    cases xs with
    | nil =>
      have hzero := hread 0 (by rw [hc]; simp)
      simp [scannedExactDisjunction, hlength, hc, hzero, exactDisjunctionClauses,
        exactDisjunction]
    | cons y ys =>
      have hzero := hread 0 (by rw [hc]; simp)
      have hone := hread 1 (by rw [hc]; simp)
      cases ys with
      | nil =>
        simp [scannedExactDisjunction, hlength, hc, hzero, hone, exactDisjunctionClauses,
          exactDisjunction]
      | cons z zs =>
        have htwo := hread 2 (by rw [hc]; simp)
        cases zs with
        | nil =>
          simp [scannedExactDisjunction, hlength, hc, hzero, hone, htwo,
            exactDisjunctionClauses, exactDisjunction, List.append_assoc]
        | cons t rest =>
          simp only [hc, List.length_cons] at hr
          omega

/-- Emit the disjunction batches, leaving the empty conjunction unchanged. -/
def exactlyOneGateCode : List Bool → List Bool :=
  clauseBatchCode exactDisjunctionFresh scannedExactDisjunction

/-- The bounded clause-batch writer runs in polynomial time. -/
theorem exactlyOneGateCode_mem_FP : exactlyOneGateCode ∈ FP :=
  clauseBatchCode_mem_FP (fun h => exactDisjunctionFresh_unary h)
    (fun hf hi hw => scannedExactDisjunction_mem_FP hf hi hw)

/-- The canonical width-three wire encodes exactly the disjunction batches. -/
theorem exactlyOneGateCode_boundedCNFCode (n : ℕ) (f : CNF) (hf : CNFThree f) :
    exactlyOneGateCode (boundedCNFCode n f) =
      boundedCNFCode (exactGateStage n f).1 (exactGateStage n f).2 := by
  exact clauseBatchCode_encode n f (fun _ _ => rfl)
    (fun i hi w => scannedExactDisjunction_encode f i w hi (hf _ (List.getElem_mem hi)))

end Permanents
