import Complexitylib.SAT.CookLevin

/-!
# Exact assignment transport along flat-variable renaming

An assignment is transported by listing the images of its true variables. Injectivity makes every
renamed read agree, including false default reads outside the original finite assignment.
-/

namespace Permanents

open Complexity.SAT

/-- Push the finite set of true variables through a variable-index map. -/
def pushAssignment (rename : ℕ → ℕ) (assignment : Assignment) : Assignment :=
  listAssign (((List.range assignment.length).filter (fun i => assignment.get i)).map rename)

/-- Injective renaming preserves every assignment read, including the false tail. -/
theorem pushAssignment_get {rename : ℕ → ℕ} (hinj : Function.Injective rename)
    (assignment : Assignment) (index : ℕ) :
    (pushAssignment rename assignment).get (rename index) = assignment.get index := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro htrue
    have hmem := listAssign_mem_of_get htrue
    obtain ⟨source, hsource, heq⟩ := List.mem_map.mp hmem
    have hsame := hinj heq
    subst source
    exact (List.mem_filter.mp hsource).2
  · intro htrue
    have hindex : index < assignment.length := by
      by_contra hnot
      have hfalse := Assignment.get_of_length_le (α := assignment) (v := index)
        (Nat.le_of_not_gt hnot)
      exact Bool.false_ne_true (hfalse.symm.trans htrue)
    exact listAssign_get_true (List.mem_map.mpr ⟨index,
      List.mem_filter.mpr ⟨List.mem_range.mpr hindex, htrue⟩, rfl⟩)

/-- Exact assignment transport preserves the evaluation of every renamed formula. -/
theorem eval_pushAssignment {rename : ℕ → ℕ} (hinj : Function.Injective rename)
    (assignment : Assignment) (formula : CNF) :
    CNF.eval (pushAssignment rename assignment) (CNF.mapVar rename formula) =
      CNF.eval assignment formula :=
  CNF.eval_mapVar_eq _ _ _ _ (fun _ _ _ _ => pushAssignment_get hinj assignment _)

/-- Lifting a flat assignment evaluates exactly the existing computation tableau. -/
theorem tableauCNF_eval_push (N : Complexity.NTM 1) (steps : ℕ) (input : List Bool)
    (assignment : Assignment) :
    CNF.eval (pushAssignment (Tableau.encOf N steps (steps + input.length + 1)) assignment)
      (tableauCNF N steps input) = CNF.eval assignment (tableauCNFFlat N steps input) := by
  rw [← tableauCNFFlat_mapVar]
  exact eval_pushAssignment (Tableau.encOf_injective N steps _) assignment _

end Permanents
