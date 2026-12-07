import SchubertSandwich.Permanents.CountingCookLevinPadding
import Complexitylib.SAT.CookLevin

/-!
# Free fixed-length witness cells in the initial configuration

Only the witness segment of the input tape is left free, with each cell restricted to zero or one.
All other start clauses and all seven computation families keep their existing flat tableau indices.
-/

noncomputable section

namespace Permanents

open Complexity
open Complexity.SAT
open Complexity.SAT.Tableau

/-- The witness input-tape cells, with tape position zero reserved for the start marker. -/
def witnessInputPosition (prefixLength width tape position : ℕ) : Prop :=
  tape = 0 ∧ prefixLength < position ∧ position ≤ prefixLength + width

/-- The witness-cell mask is decided by three natural comparisons. -/
instance (prefixLength width tape position : ℕ) :
    Decidable (witnessInputPosition prefixLength width tape position) := by
  unfold witnessInputPosition
  infer_instance

/-- A witness start cell permits zero or one; every other cell has its template symbol. -/
def freeInputClauseF (states steps positions : ℕ) (fixedPrefix : List Bool)
    (width tape position : ℕ) : Clause :=
  if witnessInputPosition fixedPrefix.length width tape position then
    [⟨true, vCellF states steps positions 0 tape position (symIdx Γ.zero)⟩,
      ⟨true, vCellF states steps positions 0 tape position (symIdx Γ.one)⟩]
  else [⟨true, vCellF states steps positions 0 tape position
    (symIdx (initCellSym (fixedPrefix ++ List.replicate width false) tape position))⟩]

/-- Start clauses with the declared witness cells free and restricted to Boolean symbols. -/
def freeStartClausesF (N : NTM 1) (steps : ℕ) (fixedPrefix : List Bool) (width : ℕ) : CNF :=
  let template := fixedPrefix ++ List.replicate width false
  let positions := steps + template.length + 1
  let states := Fintype.card N.Q
  ([⟨true, vStateF states steps positions 0 (stateIdx N N.qstart)⟩] : Clause) ::
    ((List.range 3).map (fun tape => ([⟨true, vHeadF states steps positions 0 tape 0⟩] : Clause)) ++
      (List.range 3).flatMap (fun tape => (List.range (positions + 1)).map fun position =>
        freeInputClauseF states steps positions fixedPrefix width tape position))

/-- The emitted tableau with free witness start cells and all canonical padding units. -/
def freeTableauCNF (N : NTM 1) (steps : ℕ) (fixedPrefix : List Bool) (width : ℕ) : CNF :=
  let template := fixedPrefix ++ List.replicate width false
  let positions := steps + template.length + 1
  let states := Fintype.card N.Q
  oneHotStatesF N steps positions ++ oneHotCellsF states steps positions ++
    oneHotHeadsF states steps positions ++ freeStartClausesF N steps fixedPrefix width ++
    frameClausesF states steps positions ++ activeTransitionClausesF N steps positions ++
    acceptClausesF N steps positions ++ cookLevinPaddingCNF states steps positions

end Permanents
