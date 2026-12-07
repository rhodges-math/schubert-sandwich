import SchubertSandwich.ConditionalCounting.ExceptionalValues
import SchubertSandwich.CompactIncidence.SchubertMap
import SchubertSandwich.Paper.ConditionalRadialBoundary
import SchubertSandwich.Paper.InputWordData

/-! # Exceptional values for a balanced Schubert map -/

noncomputable section

namespace Sandwich

open Set CompactIncidence ConditionalCounting Encodings

variable (z : List Bool) (hz : ValidPermutationTriple z) (hb : inputIsBalanced z)

local notation "n" => inputDimension z
local notation "u" => inputPermutation 0 z hz
local notation "v" => inputPermutation 1 z hz
local notation "w" => inputPermutation 2 z hz
local notation "bal" => Iff.mp (inputIsBalanced_iff z hz) hb
local notation "F" => schubertCoords u v w bal

/-- The images of the radial boundary and the threshold near-singular locus. -/
def conditionalExceptionalValues (τ : ℝ) : Set (Fin (coordinateDimension n) → ℝ) :=
  exceptionalValues F (euclideanLiftDerivative F) (axisCube (fun _ => 0) 1)
    (conditionalRadialBoundary n) τ

/-- The radial boundary is a closed subset of the closed unit cube. -/
theorem isCompact_conditionalRadialBoundary (r : ℕ) : IsCompact (conditionalRadialBoundary r) := by
  have he : conditionalRadialBoundary r = axisCube (fun _ => 0) 1 ∩
      ⋃ i : Fin (coordinateDimension r), ⋃ (_ : i.val < r * (r - 1)), {x | x i = 0 ∨ x i = 1} := by
    ext x
    simp only [conditionalRadialBoundary, mem_ofPred_eq, mem_inter_iff, mem_iUnion, exists_prop]
  rw [he]
  apply (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
  apply isClosed_iUnion_of_finite
  intro i
  apply isClosed_iUnion_of_finite
  intro _
  exact (isClosed_eq (continuous_apply i) continuous_const).union
    (isClosed_eq (continuous_apply i) continuous_const)

end Sandwich
