import SchubertSandwich.Permanents.CountingCookLevinTraceSupport
import SchubertSandwich.Permanents.CountingCookLevinChoicePadding

/-!
# The canonical finite trace assignment

Pulling the existing deterministic trace assignment back through the flat renaming supplies one
fixed-width bit vector. Its true support lies in active slots, including the false default tail.
-/

noncomputable section

namespace Permanents

open Complexity
open Complexity.SAT
open Complexity.SAT.Tableau

/-- The exact finite bit vector of the all-false-choice computation trace. -/
def flatTraceBits (N : NTM 1) (input : List Bool) (steps positions : ℕ) :
    Fin (cookLevinVariableCount (Fintype.card N.Q) steps positions) → Bool :=
  fun index => (fassign N input (fun _ => false) steps positions).get
    (encOf N steps positions index.val)

/-- Outside the finite box, the pulled-back deterministic trace assignment reads false. -/
theorem fassign_flat_outside (N : NTM 1) (input : List Bool) (steps positions index : ℕ)
    (hpositions : steps ≤ positions)
    (houtside : cookLevinVariableCount (Fintype.card N.Q) steps positions ≤ index) :
    (fassign N input (fun _ => false) steps positions).get
      (encOf N steps positions index) = false := by
  apply Bool.eq_false_iff.mpr
  intro htrue
  have hmem := listAssign_mem_of_get htrue
  obtain ⟨slot, hencoded, _⟩ := traceVars_has_activeSlot N input steps positions hpositions hmem
  have heq := encOf_injective N steps positions hencoded
  have hbound := (cookLevinSlotEquiv _ _ _ slot).isLt
  omega

/-- Every read of the finite bit vector agrees with the existing trace assignment's renamed read. -/
theorem flatTraceBits_get (N : NTM 1) (input : List Bool) (steps positions index : ℕ)
    (hpositions : steps ≤ positions) :
    Assignment.get (List.ofFn (flatTraceBits N input steps positions)) index =
      (fassign N input (fun _ => false) steps positions).get
        (encOf N steps positions index) := by
  by_cases hindex : index < cookLevinVariableCount (Fintype.card N.Q) steps positions
  · exact finiteAssignment_get (flatTraceBits N input steps positions) ⟨index, hindex⟩
  · rw [Assignment.get_of_length_le (by simpa using Nat.le_of_not_gt hindex),
      fassign_flat_outside N input steps positions index hpositions (Nat.le_of_not_gt hindex)]

/-- The explicit finite trace assignment satisfies every canonical padding unit. -/
theorem flatTraceBits_padding (N : NTM 1) (input : List Bool) (steps positions : ℕ)
    (hpositions : steps ≤ positions) :
    CNF.eval (List.ofFn (flatTraceBits N input steps positions))
      (cookLevinPaddingCNF (Fintype.card N.Q) steps positions) = true := by
  apply (cookLevinPadding_eval _ _ _ _).mpr
  intro slot hunused
  rw [flatTraceBits_get N input steps positions _ hpositions]
  apply Bool.eq_false_iff.mpr
  intro htrue
  have hmem := listAssign_mem_of_get htrue
  obtain ⟨activeSlot, hencoded, hactive⟩ :=
    traceVars_has_activeSlot N input steps positions hpositions hmem
  have hindex := encOf_injective N steps positions hencoded
  have heq := (cookLevinSlotEquiv _ _ _).injective (Fin.ext hindex)
  exact hunused (heq ▸ hactive)

/-- The existing trace assignment satisfies the tableau whenever its final configuration accepts. -/
theorem fassign_tableau_eval (N : NTM 1) (input : List Bool) (steps : ℕ)
    (hhalt : (fcfg N input (fun _ => false) steps).state = N.qhalt)
    (houtput : (fcfg N input (fun _ => false) steps).output.cells 1 = Γ.one) :
    CNF.eval (fassign N input (fun _ => false) steps (steps + input.length + 1))
      (tableauCNF N steps input) = true := by
  rw [tableauCNF_eval_split]
  exact ⟨fassign_oneHotStates N input _ steps _, fassign_oneHotCells N input _ steps _,
    fassign_oneHotHeads N input _ steps _ (by omega),
    fassign_startClauses N input _ steps _ rfl, fassign_frameClauses N input _ steps _,
    fassign_activeTransitionClauses N input _ steps _,
    fassign_acceptClauses N input _ steps _ (by omega) hhalt houtput⟩

/-- The canonical finite vector is a satisfying extension of every accepting fixed input. -/
theorem flatTraceBits_tableau_eval (N : NTM 1) (input : List Bool) (steps positions : ℕ)
    (hexact : steps + input.length + 1 = positions)
    (hhalt : (fcfg N input (fun _ => false) steps).state = N.qhalt)
    (houtput : (fcfg N input (fun _ => false) steps).output.cells 1 = Γ.one) :
    CNF.eval (List.ofFn (flatTraceBits N input steps positions)) (tableauCNFFlat N steps input) =
      true := by
  subst positions
  have hrename := CNF.eval_mapVar_eq
    (fassign N input (fun _ => false) steps (steps + input.length + 1))
    (List.ofFn (flatTraceBits N input steps (steps + input.length + 1)))
    (encOf N steps (steps + input.length + 1)) (tableauCNFFlat N steps input)
    (fun _ _ literal _ =>
      (flatTraceBits_get N input steps (steps + input.length + 1) literal.var (by omega)).symm)
  rw [tableauCNFFlat_mapVar] at hrename
  exact hrename.symm.trans (fassign_tableau_eval N input steps hhalt houtput)

end Permanents
