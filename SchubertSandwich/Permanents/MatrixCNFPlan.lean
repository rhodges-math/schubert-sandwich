import SchubertSandwich.Permanents.MatrixCNFNormalize

/-! # Indexed gate and clause positions

Gate outputs form consecutive blocks within the variable numbering. A long clause reads its
original literals in order, with each gate's left input read from the preceding gate
after the first. This indexed description is what the bitstring encoder writes.
-/

namespace Permanents

open Complexity.SAT

/-- A long clause with `len` literals uses `len - 1` binary OR gates. -/
def threeCNFGateCount (len : ℕ) (active : Bool) : ℕ :=
  if active = true ∨ 3 < len then len - 1 else 0

/-- The inputs of a gate use the original first literal or the preceding gate's output. -/
def threeCNFGateAt (width : ℕ) (c : Clause) (gate : ℕ) : CNF :=
  let a : Lit := if gate = 0 then c[0]?.getD ⟨false, 0⟩ else ⟨true, width + gate - 1⟩
  let b : Lit := c[gate + 1]?.getD ⟨false, 0⟩
  orGateClauses (width + gate) a b

/-- Emit all gates in the clause followed by the positive unit for the final output. -/
def threeCNFClausePlan (width : ℕ) (c : Clause) (active : Bool) : CNF :=
  let gates := threeCNFGateCount c.length active
  if gates = 0 then [c] else
    (List.range gates).flatMap (threeCNFGateAt width c) ++ [[⟨true, width + gates - 1⟩]]

private theorem gate_after_first (w : ℕ) (a b : Lit) (tail : Clause) (j : ℕ) :
    threeCNFGateAt w (a :: b :: tail) (j + 1) =
      threeCNFGateAt (w + 1) (⟨true, w⟩ :: tail) j := by
  cases j with
  | zero => simp [threeCNFGateAt]
  | succ j =>
    simp only [threeCNFGateAt, Nat.succ_ne_zero, ite_false, List.getElem?_cons_succ]
    rw [show w + (j + 1 + 1) = w + 1 + (j + 1) by omega]

private theorem gate_emit_step (w : ℕ) (a b : Lit) (tail : Clause) (active : Bool)
    (h : active = true ∨ 1 < tail.length) :
    threeCNFGateCount (a :: b :: tail).length active =
        1 + threeCNFGateCount (⟨true, w⟩ :: tail).length true ∧
      threeCNFClausePlan w (a :: b :: tail) active =
        orGateClauses w a b ++ threeCNFClausePlan (w + 1) (⟨true, w⟩ :: tail) true := by
  have hg : active = true ∨ 3 < (a :: b :: tail).length := by
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (by simp only [List.length_cons]; omega)
  have hn : threeCNFGateCount (⟨true, w⟩ :: tail).length true = tail.length := by
    simp [threeCNFGateCount]
  have hc : threeCNFGateCount (a :: b :: tail).length active = tail.length + 1 := by
    rw [threeCNFGateCount, ite_eq_left hg]
    simp
  refine ⟨by rw [hc, hn, Nat.add_comm], ?_⟩
  simp only [threeCNFClausePlan, hn, hc, Nat.add_one_ne_zero, ite_false]
  rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.append_assoc]
  have hz : threeCNFGateAt w (a :: b :: tail) 0 = orGateClauses w a b := rfl
  rw [hz]
  congr 1
  simp only [gate_after_first]
  cases tail with
  | nil => simp
  | cons l ls =>
    simp only [List.length_cons, Nat.add_one_ne_zero, ite_false]
    rw [show w + (ls.length + 1 + 1) - 1 = w + 1 + (ls.length + 1) - 1 by omega]

/-- Concatenate the individual clause plans with fresh variables assigned in clause order. -/
def threeCNFPlan : ℕ → CNF → Bool → ℕ × CNF
  | width, [], _ => (width, [])
  | width, c :: rest, active =>
    let later := threeCNFPlan (width + threeCNFGateCount c.length active) rest false
    (later.1, threeCNFClausePlan width c active ++ later.2)

private theorem drain_eq_plan (fuel width : ℕ) (done pending : CNF) (active : Bool)
    (hfuel : threeCNFWork pending ≤ fuel) :
    threeCNFDrain fuel width done pending active =
      let plan := threeCNFPlan width pending active
      (plan.1, done ++ plan.2) := by
  induction fuel generalizing width done pending active with
  | zero =>
    cases pending with
    | nil => simp only [threeCNFPlan, threeCNFDrain]
    | cons c rest =>
      change c.length + 1 + threeCNFWork rest ≤ 0 at hfuel
      omega
  | succ fuel ih =>
    cases pending with
    | nil => simp only [threeCNFPlan, threeCNFDrain, List.append_nil]
    | cons c rest =>
      have passClause (hc : threeCNFGateCount c.length active = 0) :
          threeCNFDrain fuel width (done ++ [c]) rest false =
            let plan := threeCNFPlan width (c :: rest) active
            (plan.1, done ++ plan.2) := by
        have hrest : threeCNFWork rest ≤ fuel := by
          change c.length + 1 + threeCNFWork rest ≤ fuel + 1 at hfuel
          omega
        rw [ih _ _ _ _ hrest]
        simp only [threeCNFPlan, hc, Nat.add_zero, threeCNFClausePlan, ↓reduceIte,
          List.append_assoc]
      cases c with
      | nil => exact passClause (by simp [threeCNFGateCount])
      | cons a cs =>
        cases cs with
        | nil => exact passClause (by simp [threeCNFGateCount])
        | cons b tail =>
          by_cases hg : active = true ∨ 1 < tail.length
          · have hwork : threeCNFWork ((⟨true, width⟩ :: tail) :: rest) ≤ fuel := by
              change (a :: b :: tail).length + 1 + threeCNFWork rest ≤ fuel + 1 at hfuel
              change (⟨true, width⟩ :: tail).length + 1 + threeCNFWork rest ≤ fuel
              simp only [List.length_cons] at hfuel ⊢
              omega
            rw [threeCNFDrain, ite_eq_left hg, ih _ _ _ _ hwork]
            obtain ⟨hcount, hemit⟩ := gate_emit_step width a b tail active hg
            simp only [threeCNFPlan, hcount, hemit, Nat.add_assoc, List.append_assoc]
          · have hz : threeCNFGateCount (a :: b :: tail).length active = 0 := by
              apply ite_eq_right
              intro h
              apply hg
              exact h.imp_right (by simp only [List.length_cons]; omega)
            rw [threeCNFDrain, ite_eq_right hg]
            exact passClause hz

/-- The random-access plan writes exactly the formula of the parsimonious normalizer. -/
theorem threeCNFNormalize_eq_plan (width : ℕ) (formula : CNF) :
    threeCNFNormalize width formula = threeCNFPlan width formula false := by
  simpa only [threeCNFNormalize, List.nil_append, Prod.eta] using
    drain_eq_plan (threeCNFWork formula) width [] formula false le_rfl

/-- The first new variable of a clause comes after the gates of all earlier clauses. -/
def threeCNFPlanWidth (width : ℕ) (formula : CNF) (i : ℕ) : ℕ :=
  width + ((formula.take i).map (fun c => threeCNFGateCount c.length false)).sum

/-- The formula plan is the ordered concatenation of independently indexed clause encodings. -/
theorem threeCNFPlan_eq_indexed (width : ℕ) (formula : CNF) :
    threeCNFPlan width formula false =
      (threeCNFPlanWidth width formula formula.length,
        (List.range formula.length).flatMap fun i =>
          threeCNFClausePlan (threeCNFPlanWidth width formula i) (formula[i]?.getD []) false) := by
  induction formula generalizing width with
  | nil => simp [threeCNFPlan, threeCNFPlanWidth]
  | cons c rest ih =>
    rw [threeCNFPlan, ih, List.length_cons, List.range_succ_eq_map,
      List.flatMap_cons, List.flatMap_map]
    simp [threeCNFPlanWidth, Nat.add_assoc]

end Permanents
