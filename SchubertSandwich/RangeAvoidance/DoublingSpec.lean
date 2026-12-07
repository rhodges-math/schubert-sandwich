import SchubertSandwich.RangeAvoidance.UniformSemantics

/-! # The bit-doubling map and its prefix and suffix recurrence -/

namespace RangeAvoidance

open Complexity

/-- The uniform doubling map takes exactly as many steps as its input width.
At each step the next word and the newest saved bit give the expanding map's output.
Removing that newest bit recovers the saved bits of the previous step. -/
theorem doublingMap_spec (C : List Bool → List Bool) (m : List Bool → ℕ)
    (hC : C ∈ FP) (hm : UnaryFn m)
    (hsize : ∀ x (word : List.Vector Bool (m x)),
      (C (pair x word.val)).length = m x + 1) :
    uniformIteratedMap C m ∈ FP ∧
    ∀ x (word : List.Vector Bool (m x)),
      let c := uniformTransition C m x
      iterateData c word 0 = (word, []) ∧
      (∀ step,
        let previous := iterateData c word step
        let next := iterateData c word (step + 1)
        next.1.val ++ [next.2.headD false] = C (pair x previous.1.val) ∧
          next.2.tail = previous.2) ∧
      (let result := iterateData c word (m x)
       uniformIteratedMap C m (pair x word.val) = result.1.val ++ result.2 ∧
         result.1.val.length = m x ∧ result.2.length = m x) := by
  refine ⟨uniformIteratedMap_mem_FP hC hm, fun x word => ⟨iterateData_zero _ _, ?_, ?_⟩⟩
  · intro step
    dsimp only
    rw [iterateData_succ]
    exact ⟨uniformTransition_output C m x _ (hsize x _), rfl⟩
  · exact ⟨uniformIteratedMap_pair C m x word,
      List.Vector.toList_length _, iterateData_length _ _ _⟩

end RangeAvoidance
