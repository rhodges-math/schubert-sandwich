import SchubertSandwich.Paper.SchubertInput
import SchubertSandwich.FlagVarieties.TypeA.Permutations.CanonicalWords

/-! # The restriction to nonadjacent simple reflections

The second factor is a product of simple reflections with increasing cuts and a gap
of at least two. The standard input encoding and the value of the coefficient stay fixed.
-/

noncomputable section

namespace Sandwich

open Encodings Schubert.FinPermutation
open scoped Classical

/-- A finite permutation is a product of simple reflections at pairwise nonadjacent cuts. -/
def IsNonadjacentSimpleProduct {n : ℕ} (v : Equiv.Perm (Fin n)) : Prop :=
  ∃ cuts : List (Fin (n - 1)), cuts.Pairwise (fun i j => i.val + 1 < j.val) ∧
    v = (cuts.map (fun i => adjacentTransposition (adjacentPositionOfIndex i))).prod

/-- A valid input is allowed exactly when its second permutation has the required product. -/
def NonadjacentSchubertCode (code : List Bool) : Prop :=
  ∃ valid : PaperTripleValid code,
    IsNonadjacentSimpleProduct (inputPermutation 1 (paperTripleToInternal code)
      (validPermutationTriple_translation valid))

/-- The restricted counting function returns zero on all other strings. -/
def schubertNonadj (code : List Bool) : ℕ :=
  if NonadjacentSchubertCode code then schubert code else 0

/-- Each allowed input has the original generic coefficient. -/
theorem schubertNonadj_of_mem {code : List Bool} (h : NonadjacentSchubertCode code) :
    schubertNonadj code = schubert code := by
  unfold schubertNonadj
  rw [ite_eq_left h]

/-- A string outside the restriction has zero count. -/
theorem schubertNonadj_of_not_mem {code : List Bool} (h : ¬NonadjacentSchubertCode code) :
    schubertNonadj code = 0 := by
  unfold schubertNonadj
  rw [ite_eq_right h]

/-- The output is the decoded generic coefficient in binary, and the restricted function
extends the permitted inputs by zero. -/
theorem schubertDefinition_spec :
    (∀ code (h : PaperTripleValid code),
      let z := paperTripleToInternal code
      let hz := validPermutationTriple_translation h
      (schubert code).bits = (SchubertIntersections.schubertCoefficient
        (inputPermutation 0 z hz) (inputPermutation 1 z hz) (inputPermutation 2 z hz)).bits) ∧
    (∀ code, ¬PaperTripleValid code → schubert code = 0) ∧
    ∀ code, schubertNonadj code = if NonadjacentSchubertCode code then schubert code else 0 :=
  ⟨fun _ h => congrArg Nat.bits (schubert_of_translated (validPermutationTriple_translation h)),
    fun _ h => schubert_of_invalid h, fun _ => rfl⟩

end Sandwich
