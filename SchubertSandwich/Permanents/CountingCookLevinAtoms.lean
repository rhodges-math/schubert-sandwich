import Complexitylib.SAT.CookLevin

/-!
# Uniqueness of one-hot tableau reads

Two assignments satisfying the same exactly-one constraint agree on the whole slot whenever one
true variable is shared. The represented computation state determines that common variable.
-/

namespace Permanents

open Complexity.SAT
open Complexity.SAT.Tableau

/-- A shared true variable fixes every read in two exactly-one assignments. -/
theorem oneHot_assignments_agree {first second : Assignment} {indices : List ℕ}
    (hfirst : CNF.eval first (exactlyOne indices) = true)
    (hsecond : CNF.eval second (exactlyOne indices) = true)
    {selected : ℕ} (hselected : selected ∈ indices)
    (hselectedFirst : first.get selected = true) (hselectedSecond : second.get selected = true)
    {index : ℕ} (hindex : index ∈ indices) : first.get index = second.get index := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro htrue
    have heq := oneHot_unique hfirst hindex hselected htrue hselectedFirst
    rw [heq]
    exact hselectedSecond
  · intro htrue
    have heq := oneHot_unique hsecond hindex hselected htrue hselectedSecond
    rw [heq]
    exact hselectedFirst

end Permanents
