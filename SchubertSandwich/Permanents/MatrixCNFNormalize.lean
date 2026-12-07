import SchubertSandwich.Permanents.MatrixCNFGates

/-! # Width-three formulas by binary OR trees

Short clauses pass through unchanged. Each longer clause is folded into a chain of binary
OR gates and the last gate output is required by a positive unit clause.
-/

namespace Permanents

open Complexity.SAT

/-- A formula has width at most three, including the possible empty clauses. -/
def CNFThree (formula : CNF) : Prop := ∀ c ∈ formula, (c : Clause).length ≤ 3

/-- One step of the normalization can eliminate a literal or finish a clause. -/
def threeCNFWork (formula : CNF) : ℕ :=
  formula.foldr (fun c n => c.length + 1 + n) 0

private theorem width_append {n : ℕ} {x y : CNF} :
    CNFInWidth n (x ++ y) ↔ CNFInWidth n x ∧ CNFInWidth n y := by
  unfold CNFInWidth
  simp only [List.mem_append, or_imp, forall_and]

private theorem width_mono {n m : ℕ} {f : CNF} (h : n ≤ m) (hf : CNFInWidth n f) :
    CNFInWidth m f := fun c hc l hl => (hf c hc l hl).trans_le h

private theorem three_append {x y : CNF} :
    CNFThree (x ++ y) ↔ CNFThree x ∧ CNFThree y := by
  unfold CNFThree
  simp only [List.mem_append, or_imp, forall_and]

private theorem orGate_three (n : ℕ) (a b : Lit) : CNFThree (orGateClauses n a b) := by
  intro c hc
  simp only [orGateClauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl <;> simp

/-- The successive gate outputs start at the first unused variable index. -/
def threeCNFDrain : ℕ → ℕ → CNF → CNF → Bool → ℕ × CNF
  | 0, width, done, pending, _ => (width, done ++ pending)
  | _ + 1, width, done, [], _ => (width, done)
  | fuel + 1, width, done, (a :: b :: tail) :: rest, active =>
    if active = true ∨ 1 < tail.length then
      threeCNFDrain fuel (width + 1) (done ++ orGateClauses width a b)
        ((⟨true, width⟩ :: tail) :: rest) true
    else threeCNFDrain fuel width (done ++ [a :: b :: tail]) rest false
  | fuel + 1, width, done, c :: rest, _ =>
    threeCNFDrain fuel width (done ++ [c]) rest false

/-- Preserve the declared variables and compile every long disjunction with fresh binary gates. -/
def threeCNFNormalize (width : ℕ) (formula : CNF) : ℕ × CNF :=
  threeCNFDrain (threeCNFWork formula) width [] formula false

private theorem drain_spec (fuel width : ℕ) (done pending : CNF) (active : Bool)
    (hlegal : CNFInWidth width (done ++ pending))
    (hshort : CNFThree done) (hfuel : threeCNFWork pending ≤ fuel) :
    let result := threeCNFDrain fuel width done pending active
    CNFInWidth result.1 result.2 ∧ CNFThree result.2 ∧
      countCNF result.1 result.2 = countCNF width (done ++ pending) := by
  induction fuel generalizing width done pending active with
  | zero =>
    cases pending with
    | nil =>
      simp only [threeCNFDrain, List.append_nil] at hlegal ⊢
      exact ⟨hlegal, hshort, by simp⟩
    | cons c rest =>
      simp only [threeCNFWork, List.foldr_cons] at hfuel
      omega
  | succ fuel ih =>
    cases pending with
    | nil =>
      simp only [threeCNFDrain, List.append_nil] at hlegal ⊢
      exact ⟨hlegal, hshort, by simp⟩
    | cons c rest =>
      have passClause (hc : c.length ≤ 3) :
          let result := threeCNFDrain fuel width (done ++ [c]) rest false
          CNFInWidth result.1 result.2 ∧ CNFThree result.2 ∧
            countCNF result.1 result.2 = countCNF width (done ++ c :: rest) := by
        have hlegal' : CNFInWidth width ((done ++ [c]) ++ rest) := by
          simpa only [List.append_assoc, List.singleton_append] using hlegal
        have hshort' : CNFThree (done ++ [c]) :=
          three_append.mpr ⟨hshort, fun clause hm => List.mem_singleton.mp hm ▸ hc⟩
        have hfuel' : threeCNFWork rest ≤ fuel := by
          change c.length + 1 + threeCNFWork rest ≤ fuel + 1 at hfuel
          omega
        simpa only [List.append_assoc, List.singleton_append] using
          ih width (done ++ [c]) rest false hlegal' hshort' hfuel'
      cases c with
      | nil => simpa only [threeCNFDrain] using passClause (by decide)
      | cons a cs =>
        cases cs with
        | nil => simpa only [threeCNFDrain] using passClause (by simp)
        | cons b tail =>
          by_cases hgate : active = true ∨ 1 < tail.length
          · let gates := orGateClauses width a b
            let next : CNF := (⟨true, width⟩ :: tail) :: rest
            have hgateLegal : CNFInWidth (width + 1) gates := by
              have hc := (width_append.mp hlegal).2 _ (List.mem_cons_self ..)
              exact orGateClauses_inWidth (hc a (List.mem_cons_self ..))
                (hc b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
            have hnext : CNFInWidth (width + 1) next := by
              intro clause hm lit hl
              rcases List.mem_cons.mp hm with rfl | hm
              · rcases List.mem_cons.mp hl with rfl | hl
                · exact Nat.lt_succ_self _
                · exact ((width_append.mp hlegal).2 _ (List.mem_cons_self ..) lit
                    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hl))).trans
                    (Nat.lt_succ_self _)
              · exact ((width_append.mp hlegal).2 _ (List.mem_cons_of_mem _ hm) lit hl).trans
                  (Nat.lt_succ_self _)
            have hlegal' : CNFInWidth (width + 1) ((done ++ gates) ++ next) :=
              width_append.mpr ⟨width_append.mpr ⟨
                width_mono (Nat.le_succ _) (width_append.mp hlegal).1, hgateLegal⟩, hnext⟩
            have hfuel' : threeCNFWork next ≤ fuel := by
              change (a :: b :: tail).length + 1 + threeCNFWork rest ≤ fuel + 1 at hfuel
              change (⟨true, width⟩ :: tail).length + 1 + threeCNFWork rest ≤ fuel
              simp only [List.length_cons] at hfuel ⊢
              omega
            have he := ih (width + 1) (done ++ gates) next true hlegal'
              (three_append.mpr ⟨hshort, orGate_three width a b⟩) hfuel'
            rw [threeCNFDrain, ite_eq_left hgate]
            exact ⟨he.1, he.2.1, he.2.2.trans (countCNF_orGateStep width a b tail done rest
              hlegal)⟩
          · rw [threeCNFDrain, ite_eq_right hgate]
            exact passClause (by
              have ht : ¬ 1 < tail.length := fun h => hgate (Or.inr h)
              simp only [List.length_cons]
              omega)

/-- The normalizer has only width-three clauses and preserves the satisfying count. -/
theorem threeCNFNormalize_spec (width : ℕ) (formula : CNF)
    (hlegal : CNFInWidth width formula) :
    let result := threeCNFNormalize width formula
    CNFInWidth result.1 result.2 ∧ CNFThree result.2 ∧
      countCNF result.1 result.2 = countCNF width formula := by
  simpa only [List.nil_append, threeCNFNormalize] using
    drain_spec (threeCNFWork formula) width [] formula false
      (by simpa only [List.nil_append] using hlegal)
      (fun clause h => (List.not_mem_nil h).elim) le_rfl

/-- A formula containing the empty clause has no satisfying assignment. -/
theorem countCNF_eq_zero_of_nil_mem {width : ℕ} {formula : CNF} (h : [] ∈ formula) :
    countCNF width formula = 0 := by
  apply Fintype.card_eq_zero_iff.mpr
  refine ⟨fun assignment => ?_⟩
  have hs := List.all_eq_true.mp assignment.property [] h
  simp only [Clause.eval, List.any_nil, Bool.false_eq_true] at hs

/-- The empty formula with no variables has one satisfying assignment. -/
theorem countCNF_zero_nil : countCNF 0 [] = 1 := by
  let e : FiniteSatisfyingAssignment 0 [] ≃ PUnit.{1} :=
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => ⟨Fin.elim0, CNF.eval_nil _⟩
      left_inv := fun _ => Subtype.ext (funext fun i => i.elim0)
      right_inv := fun x => Subsingleton.elim _ x }
  unfold countCNF
  rw [Fintype.card_congr e, Fintype.card_punit]

end Permanents
