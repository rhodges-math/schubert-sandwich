import SchubertSandwich.Permanents.CountingCookLevinRename

/-!
# Reading lifted flat tableau atoms

The injective renaming carries each flat state, cell and head index to its original tableau atom.
Exact assignment transport therefore reads every used flat variable without any existential choice.
-/

namespace Permanents

open Complexity
open Complexity.SAT
open Complexity.SAT.Tableau

/-- A lifted assignment reads a state atom at exactly its flat index. -/
theorem liftFlat_state_get (N : NTM 1) (steps positions : ℕ) (assignment : Assignment)
    {time state : ℕ} (htime : time ≤ steps) (hstate : state < Fintype.card N.Q) :
    (pushAssignment (encOf N steps positions) assignment).get (vState time state) =
      assignment.get (vStateF (Fintype.card N.Q) steps positions time state) := by
  have h := pushAssignment_get (encOf_injective N steps positions) assignment
    (vStateF (Fintype.card N.Q) steps positions time state)
  simpa only [encOf, flatToEnc_vStateF (Fintype.card N.Q) steps positions htime hstate] using h

/-- A lifted assignment reads a cell atom at exactly its flat index. -/
theorem liftFlat_cell_get (N : NTM 1) (steps positions : ℕ) (assignment : Assignment)
    {time tape position symbol : ℕ} (htime : time ≤ steps) (htape : tape < 3)
    (hposition : position < positions + 2) (hsymbol : symbol < 4) :
    (pushAssignment (encOf N steps positions) assignment).get (vCell time tape position symbol) =
      assignment.get (vCellF (Fintype.card N.Q) steps positions time tape position symbol) := by
  have h := pushAssignment_get (encOf_injective N steps positions) assignment
    (vCellF (Fintype.card N.Q) steps positions time tape position symbol)
  simpa only [encOf, flatToEnc_vCellF (Fintype.card N.Q) steps positions
    htime htape hposition hsymbol] using h

/-- A lifted assignment reads a head atom at exactly its flat index. -/
theorem liftFlat_head_get (N : NTM 1) (steps positions : ℕ) (assignment : Assignment)
    {time tape position : ℕ} (htime : time ≤ steps) (htape : tape < 3)
    (hposition : position < positions + 2) :
    (pushAssignment (encOf N steps positions) assignment).get (vHead time tape position) =
      assignment.get (vHeadF (Fintype.card N.Q) steps positions time tape position) := by
  have h := pushAssignment_get (encOf_injective N steps positions) assignment
    (vHeadF (Fintype.card N.Q) steps positions time tape position)
  simpa only [encOf, flatToEnc_vHeadF (Fintype.card N.Q) steps positions
    htime htape hposition] using h

end Permanents
